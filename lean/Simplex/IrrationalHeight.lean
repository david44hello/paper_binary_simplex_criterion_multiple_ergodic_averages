-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Simplex.EntropyCore
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory Finset BigOperators
namespace SimplexParity

private def prepend {m : ℕ} {α : Type} (a : α) (x : Fin m → α) :
    Fin (m + 1) → α :=
  Fin.cons a x

private lemma positive_outside_sequence (f : ℕ → ℝ) :
    ∃ x : ℝ, 0 < x ∧ ∀ n, x ≠ f n := by
  let a : ℕ → ℝ := Nat.rec (motive := fun _ => ℝ) 1 fun n y =>
    if f n ≤ y + (1 / 3 : ℝ) ^ (n + 1) then
      y + 2 * (1 / 3 : ℝ) ^ (n + 1)
    else y
  have ha (n : ℕ) :
      a (n + 1) =
        if f n ≤ a n + (1 / 3 : ℝ) ^ (n + 1) then
          a n + 2 * (1 / 3 : ℝ) ^ (n + 1)
        else a n := by
    rfl
  have hinc : Monotone a := by
    apply monotone_nat_of_le_succ
    intro n
    rw [ha]
    split
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_rfl
  have hdec : Antitone (fun n => a n + (1 / 3 : ℝ) ^ n) := by
    apply antitone_nat_of_succ_le
    intro n
    change a (n + 1) + (1 / 3 : ℝ) ^ (n + 1) ≤ a n + (1 / 3 : ℝ) ^ n
    rw [ha, pow_succ]
    split <;> linarith [show 0 < (1 / 3 : ℝ) ^ n by positivity]
  have hb (n j : ℕ) : a j ≤ a n + (1 / 3 : ℝ) ^ n := by
    rcases le_total j n with h | h
    · exact (hinc h).trans (le_add_of_nonneg_right (by positivity))
    · exact (le_add_of_nonneg_right
        (show 0 ≤ (1 / 3 : ℝ) ^ j by positivity)).trans (hdec h)
  have hbounded : BddAbove (Set.range a) := by
    refine ⟨a 0 + (1 / 3 : ℝ) ^ 0, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact hb 0 j
  let x := sSup (Set.range a)
  have hlo (n : ℕ) : a n ≤ x :=
    le_csSup hbounded (Set.mem_range_self n)
  have hhi (n : ℕ) : x ≤ a n + (1 / 3 : ℝ) ^ n := by
    apply csSup_le (Set.range_nonempty a)
    rintro _ ⟨j, rfl⟩
    exact hb n j
  refine ⟨x, ?_, ?_⟩
  · have h := hlo 0
    have hzero : a 0 = 1 := rfl
    linarith
  · intro n
    have hp : 0 < (1 / 3 : ℝ) ^ (n + 1) := by positivity
    by_cases h : f n ≤ a n + (1 / 3 : ℝ) ^ (n + 1)
    · have hx := hlo (n + 1)
      rw [ha, if_pos h] at hx
      exact ne_of_gt (by linarith)
    · have hx := hhi (n + 1)
      rw [ha, if_neg h] at hx
      exact ne_of_lt (by linarith)

private lemma positive_outside_countable {α : Type} [Countable α] [Nonempty α]
    (f : α → ℝ) : ∃ x : ℝ, 0 < x ∧ ∀ a, x ≠ f a := by
  obtain ⟨g, hg⟩ := exists_surjective_nat α
  obtain ⟨x, hx, h⟩ := positive_outside_sequence (f ∘ g)
  refine ⟨x, hx, ?_⟩
  intro a
  obtain ⟨n, rfl⟩ := hg a
  exact h n

/-- Existence of `k` strictly positive real numbers linearly independent over `ℚ`
(used for the irrational height `ℓ(g) = ∑ α_i g_i` in Sections 3.1 and 4). -/
theorem exists_pos_rat_linearIndependent (k : ℕ) :
    ∃ α : Fin k → ℝ, (∀ i : Fin k, 0 < α i) ∧ LinearIndependent ℚ α := by
  induction k with
  | zero =>
      refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
      exact linearIndependent_empty_type
  | succ k ih =>
      obtain ⟨α, hα, hli⟩ := ih
      let bad : (ℚ × (Fin k → ℚ)) → ℝ :=
        fun z => z.1⁻¹ • (-(∑ i : Fin k, z.2 i • α i))
      obtain ⟨x, hx, hbad⟩ := positive_outside_countable bad
      refine ⟨prepend x α, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => simpa [prepend] using hx
        | succ i => simpa [prepend] using hα i
      · rw [Fintype.linearIndependent_iff] at hli ⊢
        intro c hc
        rw [Fin.sum_univ_succ] at hc
        simp only [prepend, Fin.cons_zero, Fin.cons_succ] at hc
        have hc0 : c 0 = 0 := by
          by_contra hn
          apply hbad (c 0, fun i => c i.succ)
          have he : c 0 • x = -(∑ i : Fin k, c i.succ • α i) :=
            eq_neg_of_add_eq_zero_left hc
          change x = (c 0)⁻¹ • (-(∑ i : Fin k, c i.succ • α i))
          rw [← he, ← mul_smul, inv_mul_cancel₀ hn, one_smul]
        rw [hc0, zero_smul, zero_add] at hc
        have ht := hli (fun i => c i.succ) hc
        intro i
        cases i using Fin.cases with
        | zero => exact hc0
        | succ i => exact ht i

/-- Dyadic digit sets `D_j = 2^j • {0, 1}^k` (Section 4, example after Theorem 4.1). -/
def dyadicDigits (k j : ℕ) : Finset (Lat k) :=
  (Fintype.piFinset fun _ : Fin k => ({0, 1} : Finset ℤ)).image
    (fun b i => ((2 ^ j : ℕ) : ℤ) * b i)

private lemma dyadic_coordinate {k j : ℕ} {u : Lat k}
    (hu : u ∈ dyadicDigits k j) (i : Fin k) :
    u i = 0 ∨ u i = (2 : ℤ) ^ j := by
  unfold dyadicDigits at hu
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hu
  have h := Fintype.mem_piFinset.mp hb i
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h
  · left
    simp [h]
  · right
    simp [h]

private lemma dyadic_card (k j : ℕ) :
    (dyadicDigits k j).card = 2 ^ k := by
  have hinj : Function.Injective
      (fun b : Lat k => fun i => ((2 ^ j : ℕ) : ℤ) * b i) := by
    intro b c h
    funext i
    have hi := congrFun h i
    exact mul_left_cancel₀ (by positivity : ((2 ^ j : ℕ) : ℤ) ≠ 0) hi
  unfold dyadicDigits
  rw [Finset.card_image_of_injective _ hinj, Fintype.card_piFinset]
  simp

private lemma dyadic_vertex {k : ℕ} (j : ℕ) (r : Fin (k + 1)) :
    (2 : ℤ) ^ j • vertexVec r ∈ dyadicDigits k j := by
  unfold dyadicDigits
  apply Finset.mem_image.mpr
  refine ⟨vertexVec r, ?_, ?_⟩
  · apply Fintype.mem_piFinset.mpr
    intro i
    cases r using Fin.cases with
    | zero => simp [vertexVec]
    | succ r =>
        by_cases h : i = r <;> simp [vertexVec, basisVec, h]
  · funext i
    simp [Pi.smul_apply, smul_eq_mul]

private lemma dyadic_sum_bounds {k p : ℕ} (u : Fin p → Lat k)
    (hu : ∀ j, u j ∈ dyadicDigits k j.val) (i : Fin k) :
    0 ≤ (∑ j : Fin p, u j) i ∧ (∑ j : Fin p, u j) i < (2 : ℤ) ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
      have ht := ih (fun j => u j.castSucc) (fun j => hu j.castSucc)
      have hd := dyadic_coordinate (hu (Fin.last p)) i
      simp only [Fin.val_last] at hd
      rw [Fin.sum_univ_castSucc, Pi.add_apply, pow_succ]
      rcases hd with hd | hd <;> omega

private lemma dyadic_sum_unique {k p : ℕ} (u v : Fin p → Lat k)
    (hu : ∀ j, u j ∈ dyadicDigits k j.val)
    (hv : ∀ j, v j ∈ dyadicDigits k j.val)
    (he : (∑ j : Fin p, u j) = ∑ j : Fin p, v j) :
    u = v := by
  induction p with
  | zero =>
      funext i
      exact Fin.elim0 i
  | succ p ih =>
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at he
      have hlast : u (Fin.last p) = v (Fin.last p) := by
        funext i
        have h1 := dyadic_sum_bounds (fun j : Fin p => u j.castSucc)
          (fun j => hu j.castSucc) i
        have h2 := dyadic_sum_bounds (fun j : Fin p => v j.castSucc)
          (fun j => hv j.castSucc) i
        have h3 := dyadic_coordinate (hu (Fin.last p)) i
        have h4 := dyadic_coordinate (hv (Fin.last p)) i
        simp only [Fin.val_last] at h3 h4
        have hi := congrFun he i
        simp only [Pi.add_apply] at hi
        rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> omega
      rw [hlast] at he
      have hpre : (fun j : Fin p => u j.castSucc) =
          (fun j : Fin p => v j.castSucc) :=
        ih _ _ (fun j => hu j.castSucc) (fun j => hv j.castSucc)
          (add_right_cancel he)
      funext j
      cases j using Fin.lastCases with
      | last => exact hlast
      | cast j => exact congrFun hpre j

private lemma dyadic_sum_inj (k p : ℕ) :
    Set.InjOn (fun u : Fin p → Lat k => ∑ j : Fin p, u j)
      (Fintype.piFinset fun j : Fin p => dyadicDigits k j.val :
        Set (Fin p → Lat k)) := by
  intro u hu v hv he
  exact dyadic_sum_unique u v (Fintype.mem_piFinset.mp hu)
    (Fintype.mem_piFinset.mp hv) he

private lemma dyadic_radius_bound (k p : ℕ) :
    digitRadius (dyadicDigits k) p ≤ 2 ^ p + 1 := by
  have hs (j : ℕ) : (dyadicDigits k j).sup latSupNorm ≤ 2 ^ j := by
    apply Finset.sup_le
    intro u hu
    unfold latSupNorm
    apply Finset.sup_le
    intro i _
    rcases dyadic_coordinate hu i with h | h
    · simp [h]
    · have he : u i = ((2 ^ j : ℕ) : ℤ) := by simpa using h
      rw [he]
      exact le_rfl
  induction p with
  | zero => simp [digitRadius]
  | succ p ih =>
      unfold digitRadius at ih ⊢
      rw [Finset.sum_range_succ, pow_succ]
      have h := hs p
      omega

private lemma loglog_dyadic_radius (k : ℕ) :
    Tendsto (fun p : ℕ =>
      Real.log (Real.log (digitRadius (dyadicDigits k) p : ℝ)) / (p : ℝ))
      atTop (𝓝 0) := by
  let R : ℕ → ℝ := fun p => (digitRadius (dyadicDigits k) p : ℝ)
  have hlo (p : ℕ) : 2 ≤ R p := by
    have h : 2 ≤ digitRadius (dyadicDigits k) p := by
      unfold digitRadius
      omega
    unfold R
    exact_mod_cast h
  have hhi (p : ℕ) : R p ≤ (2 : ℝ) ^ (p + 1) := by
    have h := dyadic_radius_bound k p
    have hp : 0 < (2 : ℕ) ^ p := by positivity
    have h' : digitRadius (dyadicDigits k) p ≤ 2 ^ (p + 1) := by
      rw [pow_succ]
      omega
    unfold R
    exact_mod_cast h'
  have hpos (p : ℕ) : 0 < Real.log (R p) :=
    Real.log_pos (by linarith [hlo p])
  have hsmall (c : ℝ) :
      Tendsto (fun p : ℕ => c / (p : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  change Tendsto (fun p : ℕ => Real.log (Real.log (R p)) / (p : ℝ))
    atTop (𝓝 0)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    have h := (tendsto_order.1 (hsmall (Real.log (Real.log 2)))).1 b hb
    filter_upwards [h] with p hp
    have hlog : Real.log (Real.log 2) ≤ Real.log (Real.log (R p)) :=
      Real.log_le_log (Real.log_pos (by norm_num : (1 : ℝ) < 2))
        (Real.log_le_log (by norm_num) (hlo p))
    exact hp.trans_le (div_le_div_of_nonneg_right hlog (by positivity))
  · intro b hb
    have hd : 0 < b / 4 := by positivity
    have h := (tendsto_order.1 (hsmall (-Real.log (b / 4)))).2
      (b / 2) (by positivity)
    filter_upwards [h, eventually_ge_atTop 1] with p hp hp1
    have hp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
    have hp0 : 0 < (p : ℝ) := by linarith
    have hlog := Real.log_le_log (by linarith [hlo p] : 0 < R p) (hhi p)
    rw [Real.log_pow] at hlog
    push_cast at hlog
    have htwo : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog' : Real.log (R p) ≤ 2 * (p : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left htwo
        (show 0 ≤ (p : ℝ) + 1 by positivity)]
    have hu := Real.log_le_sub_one_of_pos (mul_pos hd (hpos p))
    rw [Real.log_mul hd.ne' (hpos p).ne'] at hu
    have hm := mul_le_mul_of_nonneg_left hlog' hd.le
    have hp'' := (div_lt_iff₀ hp0).mp hp
    apply (div_lt_iff₀ hp0).mpr
    linarith

/-- `dyadicDigits k` satisfies `AdmissibleDigits k` and has `digitSumSet = latticeCube k (2^p)`. -/
theorem dyadicDigits_admissible {k : ℕ} (hk : 1 ≤ k) :
    AdmissibleDigits k (dyadicDigits k) := by
  refine ⟨⟨2 ^ k, fun j => (dyadic_card k j).le⟩, ?_,
    dyadic_sum_inj k, loglog_dyadic_radius k⟩
  intro j r s _
  refine ⟨_, dyadic_vertex j s, _, dyadic_vertex j r, (2 : ℤ) ^ j,
    by positivity, ?_⟩
  rw [smul_sub]

private lemma cube_mem_iff {k n : ℕ} (z : Lat k) :
    z ∈ latticeCube k n ↔ ∀ i : Fin k, 0 ≤ z i ∧ z i < (n : ℤ) := by
  unfold latticeCube
  constructor
  · intro hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    intro i
    have hi := Finset.mem_range.mp (Fintype.mem_piFinset.mp hx i)
    dsimp only
    omega
  · intro hz
    apply Finset.mem_image.mpr
    refine ⟨fun i => (z i).toNat, ?_, ?_⟩
    · apply Fintype.mem_piFinset.mpr
      intro i
      apply Finset.mem_range.mpr
      have hi := hz i
      omega
    · funext i
      exact Int.toNat_of_nonneg (hz i).1

private lemma cube_card (k n : ℕ) :
    (latticeCube k n).card = n ^ k := by
  have hinj : Function.Injective
      (fun x : Fin k → ℕ => fun i => (x i : ℤ)) := by
    intro x y h
    funext i
    have hi : (x i : ℤ) = (y i : ℤ) := congrFun h i
    exact_mod_cast hi
  unfold latticeCube
  rw [Finset.card_image_of_injective _ hinj, Fintype.card_piFinset]
  simp

private lemma dyadic_sum_card (k p : ℕ) :
    (digitSumSet (dyadicDigits k) p).card = (2 ^ p) ^ k := by
  unfold digitSumSet
  rw [Finset.card_image_iff.mpr (dyadic_sum_inj k p), Fintype.card_piFinset]
  simp only [dyadic_card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm k p]

theorem digitSumSet_dyadicDigits (k p : ℕ) :
    digitSumSet (dyadicDigits k) p = latticeCube k (2 ^ p) := by
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    unfold digitSumSet at hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    apply (cube_mem_iff _).mpr
    intro i
    simpa using dyadic_sum_bounds u (Fintype.mem_piFinset.mp hu) i
  · rw [cube_card, dyadic_sum_card]

private lemma cube_mono {k a b : ℕ} (hab : a ≤ b) :
    latticeCube k a ⊆ latticeCube k b := by
  intro z hz
  rw [cube_mem_iff] at hz ⊢
  intro i
  have hi := hz i
  omega

private lemma restriction_entropy_mono {k : ℕ}
    (ν : Measure (BinField k)) [IsProbabilityMeasure ν]
    {F G : Finset (Lat k)} (hFG : F ⊆ G) :
    shannonEntropy ν (restrictField F) ≤ shannonEntropy ν (restrictField G) := by
  let g : (G → Bit) → F → Bit :=
    fun a i => a ⟨i.val, hFG i.property⟩
  have hm : Measurable (restrictField G) := by
    apply measurable_pi_lambda
    intro i
    exact measurable_pi_apply i.val
  have hf : ∀ a : G → Bit, MeasurableSet (restrictField G ⁻¹' {a}) :=
    fun a => hm (measurableSet_singleton a)
  exact shannonEntropy_comp_le ν (restrictField G) hf g

private lemma exists_near_dyadic (L : ℕ) (hL : 0 < L) :
    ∃ p : ℕ, L ≤ 2 ^ p ∧ 2 ^ p ≤ 2 * L := by
  induction L with
  | zero => omega
  | succ L ih =>
      by_cases h : 0 < L
      · obtain ⟨p, hp, hq⟩ := ih h
        by_cases h' : L + 1 ≤ 2 ^ p
        · exact ⟨p, h', by omega⟩
        · refine ⟨p + 1, ?_, ?_⟩ <;> rw [pow_succ] <;> omega
      · refine ⟨0, ?_, ?_⟩ <;> simp only [pow_zero] <;> omega

/-- For any stationary law `ν` on `BinField k` (`k ≥ 1`), simultaneous sparse digit-sum zero
entropy implies zero full-lattice entropy per site (`ZeroLatticeEntropy k ν`). -/
theorem zeroLatticeEntropy_of_sparseDigitZeroEntropy {k : ℕ} (hk : 1 ≤ k)
    {ν : Measure (BinField k)} (hstat : IsStationary k ν)
    (hsparse : SparseDigitZeroEntropy k ν) :
    ZeroLatticeEntropy k ν := by
  letI : IsProbabilityMeasure ν := hstat.1
  let H : ℕ → ℝ := fun L => shannonEntropy ν (restrictField (latticeCube k L))
  have hnonneg (L : ℕ) : 0 ≤ H L := shannonEntropy_nonneg ν _
  have hdy : Tendsto (fun p : ℕ => H (2 ^ p) / ((2 : ℝ) ^ p) ^ k)
      atTop (𝓝 0) := by
    let F : Finset (Lat k) → ℝ := fun s =>
      shannonEntropy ν (restrictField s) / (s.card : ℝ)
    have h : Tendsto (fun p : ℕ => F (digitSumSet (dyadicDigits k) p))
        atTop (𝓝 0) :=
      hsparse (dyadicDigits k) (dyadicDigits_admissible hk)
    simp only [digitSumSet_dyadicDigits] at h
    simpa only [F, H, cube_card, Nat.cast_pow, Nat.cast_ofNat] using h
  change Tendsto (fun L : ℕ => ((L : ℝ) ^ k)⁻¹ * H L) atTop (𝓝 0)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    exact Filter.Eventually.of_forall fun L =>
      hb.trans_le (mul_nonneg (by positivity) (hnonneg L))
  · intro b hb
    have hc : 0 < (2 : ℝ) ^ k := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((tendsto_order.1 hdy).2 (b / (2 : ℝ) ^ k) (by positivity))
    filter_upwards [eventually_ge_atTop (2 ^ N + 1)] with L hL
    have hL0 : 0 < L := (Nat.succ_pos (2 ^ N)).trans_le hL
    obtain ⟨p, hp, hq⟩ := exists_near_dyadic L hL0
    have hNp : N ≤ p := by
      by_contra h
      have h' : p ≤ N := by omega
      have hh := Nat.pow_le_pow_right (by decide : 0 < 2) h'
      omega
    have hmono : H L ≤ H (2 ^ p) :=
      restriction_entropy_mono ν (cube_mono hp)
    have hpow : ((2 : ℝ) ^ p) ^ k ≤ (2 : ℝ) ^ k * (L : ℝ) ^ k := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast hq
    have hL' : 0 < (L : ℝ) ^ k := by positivity
    have hp' : 0 < ((2 : ℝ) ^ p) ^ k := by positivity
    calc
      ((L : ℝ) ^ k)⁻¹ * H L = H L / (L : ℝ) ^ k := by
        rw [div_eq_inv_mul]
      _ ≤ (2 : ℝ) ^ k * (H (2 ^ p) / ((2 : ℝ) ^ p) ^ k) := by
        rw [← mul_div_assoc]
        apply (div_le_div_iff₀ hL' hp').mpr
        calc
          H L * ((2 : ℝ) ^ p) ^ k
              ≤ H (2 ^ p) * ((2 : ℝ) ^ p) ^ k :=
            mul_le_mul_of_nonneg_right hmono hp'.le
          _ ≤ H (2 ^ p) * ((2 : ℝ) ^ k * (L : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left hpow (hnonneg _)
          _ = (2 : ℝ) ^ k * H (2 ^ p) * (L : ℝ) ^ k := by ring
      _ < b := by
        rw [mul_comm]
        exact (lt_div_iff₀ hc).mp (hN p hNp)

private lemma log_two_le_three_quarters : Real.log 2 ≤ 3 / 4 := by
  rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [show (3 : ℝ) / 4 = (5 : ℕ) * (3 / 20 : ℝ) by norm_num,
    Real.exp_nat_mul]
  calc
    (2 : ℝ) ≤ (3 / 20 + 1 : ℝ) ^ 5 := by norm_num
    _ ≤ Real.exp (3 / 20) ^ 5 :=
      pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) _

private lemma bernoulli_integrable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hm : Measurable X) (hv : ∀ ω, X ω = 0 ∨ X ω = 1) :
    Integrable X μ := by
  apply (integrable_const (μ := μ) (1 : ℝ)).mono' hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ω => by
    rcases hv ω with h | h <;> simp [h]

private lemma bernoulli_exp_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hm : Measurable X) (hv : ∀ ω, X ω = 0 ∨ X ω = 1)
    {p : ℝ} (hp : p ≤ ∫ ω, X ω ∂μ) :
    (∫ ω, Real.exp (-Real.log 2 * X ω) ∂μ) ≤ Real.exp (-(p / 2)) := by
  have hi := bernoulli_integrable (μ := μ) X hm hv
  have he : (fun ω => Real.exp (-Real.log 2 * X ω)) =
      (fun ω => 1 - (1 / 2 : ℝ) * X ω) := by
    funext ω
    rcases hv ω with h | h
    · simp [h]
    · rw [h, mul_one, Real.exp_neg,
        Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
  have hone : (∫ _ : Ω, (1 : ℝ) ∂μ) = 1 := by simp
  rw [he, integral_sub (integrable_const _) (hi.const_mul _),
    integral_const_mul, hone]
  linarith [Real.add_one_le_exp (-(p / 2))]

private lemma exp_lower_event {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (S : Ω → ℝ) (hm : Measurable S) (hn : ∀ ω, 0 ≤ S ω)
    (t c : ℝ) (ht : t ≤ 0) :
    (μ {ω | S ω < c}).toReal * Real.exp (t * c) ≤
      ∫ ω, Real.exp (t * S ω) ∂μ := by
  let E := {ω | S ω < c}
  have hE : MeasurableSet E := measurableSet_lt hm measurable_const
  have hme : Measurable (fun ω => Real.exp (t * S ω)) :=
    (measurable_const.mul hm).exp
  have hi : Integrable (fun ω => Real.exp (t * S ω)) μ := by
    apply (integrable_const (μ := μ) (1 : ℝ)).mono' hme.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ht (hn ω))
  change (μ E).toReal * Real.exp (t * c) ≤ _
  calc
    _ = ∫ ω, E.indicator (fun _ => Real.exp (t * c)) ω ∂μ := by
      rw [integral_indicator hE, setIntegral_const, smul_eq_mul] <;> rfl
    _ ≤ ∫ ω, Real.exp (t * S ω) ∂μ := by
      apply integral_mono ((integrable_const _).indicator hE) hi
      intro ω
      by_cases hω : ω ∈ E
      · rw [Set.indicator_of_mem hω]
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonpos_left (le_of_lt hω) ht
      · rw [Set.indicator_of_notMem hω]
        exact (Real.exp_pos _).le

/-- Elementary Chernoff lower-tail bound for independent Bernoulli indicators (Section 4):
if `X : Fin n → Ω → ℝ` are independent `{0, 1}`-valued measurable variables with
`∫ X_r ≥ p₀ > 0`, then `μ {ω | ∑ r, X r ω < (p₀ / 2) * n} ≤ exp(-(p₀ / 8) * n)`. -/
theorem bernoulli_lower_tail_exp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    (X : Fin n → Ω → ℝ)
    (hmeas : ∀ r, Measurable (X r))
    (hval : ∀ r ω, X r ω = 0 ∨ X r ω = 1)
    (hindep : ∀ t : ℝ, ∫ ω, Real.exp (t * ∑ r : Fin n, X r ω) ∂μ =
      ∏ r : Fin n, ∫ ω, Real.exp (t * X r ω) ∂μ)
    {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ ≤ 1)
    (hmean : ∀ r, p₀ ≤ ∫ ω, X r ω ∂μ) :
    (μ {ω | ∑ r : Fin n, X r ω < (p₀ / 2) * (n : ℝ)}).toReal ≤
      Real.exp (-(p₀ / 8) * (n : ℝ)) := by
  let S : Ω → ℝ := fun ω => ∑ r : Fin n, X r ω
  let t : ℝ := -Real.log 2
  let c : ℝ := (p₀ / 2) * (n : ℝ)
  have ht : t ≤ 0 :=
    neg_nonpos.mpr (Real.log_nonneg (by norm_num))
  have hms (s : Finset (Fin n)) :
      Measurable (fun ω => ∑ r ∈ s, X r ω) := by
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact measurable_const
    | @insert r s hr ih =>
        simp only [Finset.sum_insert hr]
        exact (hmeas r).add ih
  have hmS : Measurable S := hms Finset.univ
  have hnS (ω : Ω) : 0 ≤ S ω := by
    apply Finset.sum_nonneg
    intro r _
    rcases hval r ω with h | h <;> simp [h]
  have hlow := exp_lower_event (μ := μ) S hmS hnS t c ht
  have hmgf : (∫ ω, Real.exp (t * S ω) ∂μ) ≤
      Real.exp ((n : ℝ) * (-(p₀ / 2))) := by
    unfold S
    rw [hindep t, Real.exp_nat_mul]
    let M : Fin n → ℝ := fun r => ∫ ω, Real.exp (t * X r ω) ∂μ
    have hM (r : Fin n) : 0 ≤ M r :=
      integral_nonneg fun ω => (Real.exp_pos _).le
    have hbound (r : Fin n) : M r ≤ Real.exp (-(p₀ / 2)) :=
      bernoulli_exp_integral (μ := μ) (X r) (hmeas r) (hval r) (hmean r)
    have hprod (s : Finset (Fin n)) :
        (∏ r ∈ s, M r) ≤ Real.exp (-(p₀ / 2)) ^ s.card := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert r s hr ih =>
          rw [Finset.prod_insert hr, Finset.card_insert_of_notMem hr, pow_succ']
          exact (mul_le_mul_of_nonneg_left ih (hM r)).trans
            (mul_le_mul_of_nonneg_right (hbound r)
              (pow_nonneg (Real.exp_pos _).le _))
    simpa only [M, Finset.card_univ, Fintype.card_fin] using hprod Finset.univ
  change (μ {ω | S ω < c}).toReal ≤ _
  apply le_of_mul_le_mul_right _ (Real.exp_pos (t * c))
  refine hlow.trans (hmgf.trans ?_)
  rw [← Real.exp_add, Real.exp_le_exp]
  dsimp only [t, c]
  have hlog := mul_le_mul_of_nonneg_right log_two_le_three_quarters
    (show 0 ≤ p₀ * (n : ℝ) by positivity)
  linarith

private def favg {α : Type} (s : Finset α) (f : α → ℝ) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ i ∈ s, f i

private lemma favg_congr {α : Type} {s : Finset α} {f g : α → ℝ}
    (h : ∀ i, f i = g i) : favg s f = favg s g :=
  congrArg (favg s) (funext h)

private lemma favg_mono {α : Type} {s : Finset α} {f g : α → ℝ}
    (h : ∀ i, f i ≤ g i) : favg s f ≤ favg s g := by
  unfold favg
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun i _ => h i)) (by positivity)

private lemma favg_nonneg {α : Type} {s : Finset α} {f : α → ℝ}
    (h : ∀ i, 0 ≤ f i) : 0 ≤ favg s f := by
  unfold favg
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun i _ => h i))

private lemma favg_const {α : Type} (s : Finset α) (hs : s.Nonempty)
    (c : ℝ) : favg s (fun _ => c) = c := by
  have hc : (s.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr hs).ne'
  rw [favg, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hc, one_mul]

private lemma favg_add {α : Type} (s : Finset α) (f g : α → ℝ) :
    favg s (fun i => f i + g i) = favg s f + favg s g := by
  simp only [favg, Finset.sum_add_distrib, mul_add]

private lemma favg_sub {α : Type} (s : Finset α) (f g : α → ℝ) :
    favg s (fun i => f i - g i) = favg s f - favg s g := by
  simp only [favg, Finset.sum_sub_distrib, mul_sub]

private lemma favg_mul_left {α : Type} (s : Finset α) (c : ℝ) (f : α → ℝ) :
    favg s (fun i => c * f i) = c * favg s f := by
  simp only [favg, ← Finset.mul_sum]
  ring

private lemma favg_mul_right {α : Type} (s : Finset α) (c : ℝ) (f : α → ℝ) :
    favg s (fun i => f i * c) = favg s f * c := by
  simp only [favg, ← Finset.sum_mul]
  ring

private lemma favg_swap {α β : Type} (s : Finset α) (t : Finset β)
    (f : α → β → ℝ) :
    favg s (fun i => favg t (fun j => f i j)) =
      favg t (fun j => favg s (fun i => f i j)) := by
  simp only [favg, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

private lemma favg_rotate {α β : Type} (s : Finset α) (t : Finset β)
    (f : α → β → β → ℝ) :
    favg s (fun x => favg t (fun i => favg t (fun j => f x i j))) =
      favg t (fun i => favg t (fun j => favg s (fun x => f x i j))) := by
  rw [favg_swap]
  apply favg_congr
  intro i
  rw [favg_swap]

private lemma favg_sq {α : Type} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) :
    (favg s f) ^ 2 ≤ favg s (fun i => f i ^ 2) := by
  let a := favg s f
  have h : 0 ≤ favg s (fun i => (f i - a) ^ 2) :=
    favg_nonneg fun i => sq_nonneg _
  have he : favg s (fun i => (f i - a) ^ 2) =
      favg s (fun i => f i ^ 2) - (2 * a) * favg s f + a ^ 2 := by
    calc
      _ = favg s (fun i => f i ^ 2 - (2 * a) * f i + a ^ 2) := by
        apply favg_congr
        intro i
        ring
      _ = _ := by
        rw [favg_add, favg_sub, favg_mul_left, favg_const s hs]
  rw [he] at h
  dsimp only [a] at h
  linarith

private lemma favg_pow_two {α : Type} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ) :
    (favg s f) ^ (2 ^ n) ≤ favg s (fun i => f i ^ (2 ^ n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, pow_mul]
      have h0 : 0 ≤ favg s f := favg_nonneg hf
      calc
        _ ≤ (favg s (fun i => f i ^ (2 ^ n))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) ih _
        _ ≤ favg s (fun i => (f i ^ (2 ^ n)) ^ 2) :=
          favg_sq s hs _
        _ = _ := by
          apply favg_congr
          intro i
          rw [pow_mul]

private lemma favg_sq_expand {α : Type} (s : Finset α) (f : α → ℝ) :
    (favg s f) ^ 2 = favg s (fun i => favg s (fun j => f i * f j)) := by
  simp only [favg_mul_left, favg_mul_right, pow_two]

private def realSign (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else -1

private lemma realSign_mul (x : ℝ) : realSign x * x = |x| := by
  unfold realSign
  split
  next h => simp [abs_of_nonneg h]
  next h => simp [abs_of_neg (lt_of_not_ge h)]

private lemma abs_realSign (x : ℝ) : |realSign x| = 1 := by
  unfold realSign
  split <;> simp

private lemma favg_duplicate (I V : Finset ℕ) (hV : V.Nonempty)
    (A : ℕ → ℝ) (hA : ∀ v, |A v| ≤ 1) (G : ℕ → ℕ → ℝ) :
    (favg I (fun i => |favg V (fun v => A v * G i v)|)) ^ 2 ≤
      favg I (fun i => favg I (fun j =>
        |favg V (fun v => G i v * G j v)|)) := by
  let y := fun i => favg V (fun v => A v * G i v)
  let σ := fun i => realSign (y i)
  let Z := fun i v => σ i * G i v
  have hσ (i : ℕ) : |σ i| = 1 := abs_realSign _
  have he :
      favg I (fun i => |favg V (fun v => A v * G i v)|) =
        favg V (fun v => A v * favg I (fun i => Z i v)) := by
    calc
      _ = favg I (fun i => favg V (fun v => A v * Z i v)) := by
        apply favg_congr
        intro i
        change |y i| = _
        rw [← realSign_mul]
        change σ i * favg V (fun v => A v * G i v) = _
        rw [← favg_mul_left]
        apply favg_congr
        intro v
        dsimp only [Z]
        ring
      _ = _ := by
        rw [favg_swap]
        apply favg_congr
        intro v
        rw [favg_mul_left]
  rw [he]
  calc
    _ ≤ favg V (fun v => (A v * favg I (fun i => Z i v)) ^ 2) :=
      favg_sq V hV _
    _ ≤ favg V (fun v => (favg I (fun i => Z i v)) ^ 2) := by
      apply favg_mono
      intro v
      have hsq : A v ^ 2 ≤ 1 := by
        simpa only [sq_abs, one_pow] using
          pow_le_pow_left₀ (abs_nonneg (A v)) (hA v) 2
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) hsq
    _ = favg V (fun v => favg I (fun i => favg I (fun j =>
          Z i v * Z j v))) := by
      apply favg_congr
      intro v
      exact favg_sq_expand I (fun i => Z i v)
    _ = favg I (fun i => favg I (fun j => favg V (fun v =>
          Z i v * Z j v))) :=
      favg_rotate V I (fun v i j => Z i v * Z j v)
    _ ≤ _ := by
      apply favg_mono
      intro i
      apply favg_mono
      intro j
      calc
        _ = (σ i * σ j) * favg V (fun v => G i v * G j v) := by
          rw [← favg_mul_left]
          apply favg_congr
          intro v
          dsimp only [Z]
          ring
        _ ≤ |(σ i * σ j) * favg V (fun v => G i v * G j v)| :=
          le_abs_self _
        _ = _ := by rw [abs_mul, abs_mul, hσ, hσ, one_mul, one_mul]

private def prependEquiv (m : ℕ) (α : Type) :
    α × (Fin m → α) ≃ (Fin (m + 1) → α) where
  toFun z := prepend z.1 z.2
  invFun x := (x 0, fun i => x i.succ)
  left_inv z := by
    rcases z with ⟨a, x⟩
    simp [prepend]
  right_inv x := by
    funext i
    cases i using Fin.cases <;> simp [prepend]

private lemma favg_pi_split {m : ℕ} (I : Fin (m + 1) → Finset ℕ)
    (f : (Fin (m + 1) → ℕ) → ℝ) :
    favg (Fintype.piFinset I) f =
      favg (I 0) (fun a =>
        favg (Fintype.piFinset (fun j : Fin m => I j.succ))
          (fun x => f (prepend a x))) := by
  classical
  let T := Fintype.piFinset (fun j : Fin m => I j.succ)
  let e := prependEquiv m ℕ
  have he (z : ℕ × (Fin m → ℕ)) : e z = prepend z.1 z.2 := rfl
  have hset : Fintype.piFinset I = ((I 0) ×ˢ T).image e := by
    ext x
    constructor
    · intro hx
      have h := Fintype.mem_piFinset.mp hx
      apply Finset.mem_image.mpr
      refine ⟨(x 0, fun j => x j.succ), ?_, ?_⟩
      · exact Finset.mem_product.mpr
          ⟨h 0, Fintype.mem_piFinset.mpr (fun j => h j.succ)⟩
      · exact e.apply_symm_apply x
    · intro hx
      obtain ⟨⟨a, y⟩, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨ha, ht⟩ := Finset.mem_product.mp hy
      have ht' := Fintype.mem_piFinset.mp ht
      apply Fintype.mem_piFinset.mpr
      intro j
      cases j using Fin.cases with
      | zero => simpa [he, prepend] using ha
      | succ j => simpa [he, prepend] using ht' j
  change favg (Fintype.piFinset I) f =
    favg (I 0) (fun a => favg T (fun x => f (prepend a x)))
  rw [hset]
  simp only [favg, Finset.card_image_of_injective _ e.injective,
    Finset.sum_image e.injective.injOn, Finset.card_product, Nat.cast_mul,
    Finset.sum_product, he, ← Finset.mul_sum, mul_inv_rev]
  ring

private lemma prod_bool_split {m : ℕ}
    (g : (Fin (m + 1) → Bool) → ℝ) :
    (∏ w : Fin (m + 1) → Bool, g w) =
      ∏ w : Fin m → Bool, g (prepend false w) * g (prepend true w) := by
  let e := prependEquiv m Bool
  have he := Fintype.prod_equiv e (fun z => g (e z)) g (fun _ => rfl)
  have hb : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [← he, Fintype.prod_prod_type, hb, Finset.prod_insert (by decide),
    Finset.prod_singleton, Finset.prod_mul_distrib]
  rfl

private def corner {m : ℕ} (x y : Fin m → ℕ) (w : Fin m → Bool) :
    Fin m → ℕ :=
  fun j => if w j then y j else x j

private lemma corner_false {m : ℕ} (a b : ℕ) (x y : Fin m → ℕ)
    (w : Fin m → Bool) :
    corner (prepend a x) (prepend b y) (prepend false w) =
      prepend a (corner x y w) := by
  funext i
  cases i using Fin.cases <;> simp [corner, prepend]

private lemma corner_true {m : ℕ} (a b : ℕ) (x y : Fin m → ℕ)
    (w : Fin m → Bool) :
    corner (prepend a x) (prepend b y) (prepend true w) =
      prepend b (corner x y w) := by
  funext i
  cases i using Fin.cases <;> simp [corner, prepend]

private def csInput {m : ℕ} (V : Finset ℕ)
    (f : Fin m → (Fin m → ℕ) → ℕ → ℝ)
    (B : (Fin m → ℕ) → ℕ → ℝ) (x : Fin m → ℕ) : ℝ :=
  |favg V (fun v => (∏ j : Fin m, f j x v) * B x v)|

private def csOutput {m : ℕ} (V : Finset ℕ)
    (B : (Fin m → ℕ) → ℕ → ℝ) (x y : Fin m → ℕ) : ℝ :=
  |favg V (fun v => ∏ w : Fin m → Bool, B (corner x y w) v)|

private def duplicatedFactors {m : ℕ}
    (f : Fin (m + 1) → (Fin (m + 1) → ℕ) → ℕ → ℝ)
    (a b : ℕ) (j : Fin m) (x : Fin m → ℕ) (v : ℕ) : ℝ :=
  f j.succ (prepend a x) v * f j.succ (prepend b x) v

private def duplicatedB {m : ℕ}
    (B : (Fin (m + 1) → ℕ) → ℕ → ℝ)
    (a b : ℕ) (x : Fin m → ℕ) (v : ℕ) : ℝ :=
  B (prepend a x) v * B (prepend b x) v

private lemma duplicatedFactors_indep {m : ℕ}
    (f : Fin (m + 1) → (Fin (m + 1) → ℕ) → ℕ → ℝ)
    (hf : ∀ j h h' v, (∀ i ≠ j, h i = h' i) → f j h v = f j h' v)
    (a b : ℕ) (j : Fin m) (x y : Fin m → ℕ) (v : ℕ)
    (hxy : ∀ i ≠ j, x i = y i) :
    duplicatedFactors f a b j x v = duplicatedFactors f a b j y v := by
  have he (c : ℕ) : f j.succ (prepend c x) v = f j.succ (prepend c y) v := by
    apply hf
    intro i hi
    cases i using Fin.cases with
    | zero => simp [prepend]
    | succ i =>
        have hij : i ≠ j := fun h => hi (congrArg Fin.succ h)
        simpa [prepend] using hxy i hij
  unfold duplicatedFactors
  rw [he a, he b]

private lemma duplicatedFactors_bound {m : ℕ}
    (f : Fin (m + 1) → (Fin (m + 1) → ℕ) → ℕ → ℝ)
    (hf : ∀ j h v, |f j h v| ≤ 1)
    (a b : ℕ) (j : Fin m) (x : Fin m → ℕ) (v : ℕ) :
    |duplicatedFactors f a b j x v| ≤ 1 := by
  unfold duplicatedFactors
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (hf _ _ _) (abs_nonneg _)).trans
    (by rw [one_mul]; exact hf _ _ _)

private lemma csOutput_prepend {m : ℕ} (V : Finset ℕ)
    (B : (Fin (m + 1) → ℕ) → ℕ → ℝ)
    (a b : ℕ) (x y : Fin m → ℕ) :
    csOutput V B (prepend a x) (prepend b y) =
      csOutput V (duplicatedB B a b) x y := by
  unfold csOutput
  apply congrArg (fun z : ℝ => |z|)
  apply favg_congr
  intro v
  rw [prod_bool_split]
  apply Finset.prod_congr rfl
  intro w _
  rw [corner_false, corner_true]
  rfl

private lemma csInput_duplicate {m : ℕ} (I V : Finset ℕ) (hV : V.Nonempty)
    (f : Fin (m + 1) → (Fin (m + 1) → ℕ) → ℕ → ℝ)
    (hfindep : ∀ j h h' v, (∀ i ≠ j, h i = h' i) → f j h v = f j h' v)
    (hfbd : ∀ j h v, |f j h v| ≤ 1)
    (B : (Fin (m + 1) → ℕ) → ℕ → ℝ) (x : Fin m → ℕ) :
    (favg I (fun a => csInput V f B (prepend a x))) ^ 2 ≤
      favg I (fun a => favg I (fun b =>
        csInput V (duplicatedFactors f a b) (duplicatedB B a b) x)) := by
  let A : ℕ → ℝ := f 0 (prepend 0 x)
  let G : ℕ → ℕ → ℝ := fun a v =>
    (∏ j : Fin m, f j.succ (prepend a x) v) * B (prepend a x) v
  have hA (v : ℕ) : |A v| ≤ 1 := hfbd _ _ _
  have he (a v : ℕ) : f 0 (prepend a x) v = A v := by
    apply hfindep
    intro i hi
    cases i using Fin.cases with
    | zero => exact (hi rfl).elim
    | succ i => simp [prepend]
  have hin (a : ℕ) :
      csInput V f B (prepend a x) = |favg V (fun v => A v * G a v)| := by
    unfold csInput
    apply congrArg (fun z : ℝ => |z|)
    apply favg_congr
    intro v
    rw [Fin.prod_univ_succ, he, mul_assoc] <;> rfl
  simp only [hin]
  refine (favg_duplicate I V hV A hA G).trans ?_
  apply favg_mono
  intro a
  apply favg_mono
  intro b
  apply le_of_eq
  unfold csInput
  apply congrArg (fun z : ℝ => |z|)
  apply favg_congr
  intro v
  dsimp only [G, duplicatedFactors, duplicatedB]
  rw [Finset.prod_mul_distrib]
  ring

private lemma cs_first_step {m : ℕ}
    (I : Fin (m + 1) → Finset ℕ)
    (V : Finset ℕ) (hV : V.Nonempty)
    (f : Fin (m + 1) → (Fin (m + 1) → ℕ) → ℕ → ℝ)
    (hfindep : ∀ j h h' v, (∀ i ≠ j, h i = h' i) → f j h v = f j h' v)
    (hfbd : ∀ j h v, |f j h v| ≤ 1)
    (B : (Fin (m + 1) → ℕ) → ℕ → ℝ)
    (hT : (Fintype.piFinset (fun j : Fin m => I j.succ)).Nonempty) :
    (favg (Fintype.piFinset I) (csInput V f B)) ^ 2 ≤
      favg (I 0) (fun a => favg (I 0) (fun b =>
        favg (Fintype.piFinset (fun j : Fin m => I j.succ))
          (csInput V (duplicatedFactors f a b) (duplicatedB B a b)))) := by
  let T := Fintype.piFinset (fun j : Fin m => I j.succ)
  rw [favg_pi_split, favg_swap]
  calc
    _ ≤ favg T (fun x =>
        (favg (I 0) (fun a => csInput V f B (prepend a x))) ^ 2) :=
      favg_sq T hT _
    _ ≤ favg T (fun x => favg (I 0) (fun a => favg (I 0) (fun b =>
        csInput V (duplicatedFactors f a b) (duplicatedB B a b) x))) := by
      apply favg_mono
      intro x
      exact csInput_duplicate (I 0) V hV f hfindep hfbd B x
    _ = _ := favg_rotate T (I 0) (fun x a b =>
      csInput V (duplicatedFactors f a b) (duplicatedB B a b) x)

private lemma cs_output_split {m : ℕ} (I : Fin (m + 1) → Finset ℕ)
    (V : Finset ℕ) (B : (Fin (m + 1) → ℕ) → ℕ → ℝ) :
    favg (Fintype.piFinset I) (fun x =>
      favg (Fintype.piFinset I) (csOutput V B x)) =
      favg (I 0) (fun a => favg (I 0) (fun b =>
        favg (Fintype.piFinset (fun j : Fin m => I j.succ)) (fun x =>
          favg (Fintype.piFinset (fun j : Fin m => I j.succ))
            (csOutput V (duplicatedB B a b) x)))) := by
  rw [favg_pi_split]
  apply favg_congr
  intro a
  simp only [favg_pi_split I]
  rw [favg_swap]
  apply favg_congr
  intro b
  apply favg_congr
  intro x
  apply favg_congr
  intro y
  exact csOutput_prepend V B a b x y

private lemma cs_zero (I : Fin 0 → Finset ℕ) (V : Finset ℕ)
    (f : Fin 0 → (Fin 0 → ℕ) → ℕ → ℝ)
    (B : (Fin 0 → ℕ) → ℕ → ℝ) :
    (favg (Fintype.piFinset I) (csInput V f B)) ^ (2 ^ 0) ≤
      favg (Fintype.piFinset I) (fun x =>
        favg (Fintype.piFinset I) (csOutput V B x)) := by
  let x : Fin 0 → ℕ := fun _ => 0
  let w : Fin 0 → Bool := fun _ => false
  have hx (y : Fin 0 → ℕ) : y = x := by
    funext i
    exact Fin.elim0 i
  have hw (z : Fin 0 → Bool) : z = w := by
    funext i
    exact Fin.elim0 i
  have hi : Fintype.piFinset I = {x} := by
    ext y
    rw [Fintype.mem_piFinset, Finset.mem_singleton]
    exact ⟨fun _ => hx y, fun _ i => Fin.elim0 i⟩
  have hu : (Finset.univ : Finset (Fin 0 → Bool)) = {w} := by
    ext z
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact hw z
  have hc (a b : Fin 0 → ℕ) (z : Fin 0 → Bool) :
      corner a b z = a := by
    funext i
    exact Fin.elim0 i
  simp [hi, csInput, csOutput, favg, hu, hc]

set_option maxHeartbeats 800000 in
private lemma cs_induction (V : Finset ℕ) (hV : V.Nonempty) {m : ℕ}
    (I : Fin m → Finset ℕ) (hI : ∀ j, (I j).Nonempty)
    (f : Fin m → (Fin m → ℕ) → ℕ → ℝ)
    (hfindep : ∀ j h h' v, (∀ i ≠ j, h i = h' i) → f j h v = f j h' v)
    (hfbd : ∀ j h v, |f j h v| ≤ 1)
    (B : (Fin m → ℕ) → ℕ → ℝ) :
    (favg (Fintype.piFinset I) (csInput V f B)) ^ (2 ^ m) ≤
      favg (Fintype.piFinset I) (fun x =>
        favg (Fintype.piFinset I) (csOutput V B x)) := by
  classical
  induction m with
  | zero => exact cs_zero I V f B
  | succ m ih =>
      let J : Fin m → Finset ℕ := fun j => I j.succ
      let T := Fintype.piFinset J
      have hJ (j : Fin m) : (J j).Nonempty := hI j.succ
      have hT : T.Nonempty := by
        refine ⟨fun j => Classical.choose (hJ j), ?_⟩
        exact Fintype.mem_piFinset.mpr (fun j => Classical.choose_spec (hJ j))
      let U : ℕ → ℕ → ℝ := fun a b =>
        favg T (csInput V (duplicatedFactors f a b) (duplicatedB B a b))
      let W : ℕ → ℕ → ℝ := fun a b =>
        favg T (fun x => favg T (csOutput V (duplicatedB B a b) x))
      have hU (a b : ℕ) : 0 ≤ U a b := by
        apply favg_nonneg
        intro x
        exact abs_nonneg _
      have hUW (a b : ℕ) : U a b ^ (2 ^ m) ≤ W a b := by
        exact ih J hJ (duplicatedFactors f a b)
          (duplicatedFactors_indep f hfindep a b)
          (duplicatedFactors_bound f hfbd a b) (duplicatedB B a b)
      have hs :
          (favg (Fintype.piFinset I) (csInput V f B)) ^ 2 ≤
            favg (I 0) (fun a => favg (I 0) (U a)) :=
        cs_first_step I V hV f hfindep hfbd B hT
      calc
        _ = ((favg (Fintype.piFinset I) (csInput V f B)) ^ 2) ^
            (2 ^ m) := by rw [pow_succ', pow_mul]
        _ ≤ (favg (I 0) (fun a => favg (I 0) (U a))) ^ (2 ^ m) :=
          pow_le_pow_left₀ (sq_nonneg _) hs _
        _ ≤ favg (I 0) (fun a => (favg (I 0) (U a)) ^ (2 ^ m)) :=
          favg_pow_two (I 0) (hI 0) _ (fun a => favg_nonneg (hU a)) m
        _ ≤ favg (I 0) (fun a =>
            favg (I 0) (fun b => U a b ^ (2 ^ m))) := by
          apply favg_mono
          intro a
          exact favg_pow_two (I 0) (hI 0) (U a) (hU a) m
        _ ≤ favg (I 0) (fun a => favg (I 0) (W a)) := by
          apply favg_mono
          intro a
          exact favg_mono (hUW a)
        _ = _ := (cs_output_split I V B).symm

/-- Iterated Cauchy–Schwarz duplication inequality over `m` finite index sets (Sections 3.1 & 4):
for any finite nonempty index sets `I : Fin m → Finset ℕ`, `V : Finset ℕ` (nonempty),
bounded factors `f : Fin m → (Fin m → ℕ) → ℕ → ℝ` where `f j` does not depend on coordinate `j`
and `|f j h v| ≤ 1`, and `B : (Fin m → ℕ) → ℕ → ℝ`,
let `avgH g := (∏ j, (I j).card : ℝ)⁻¹ * ∑ h ∈ Fintype.piFinset I, g h` and
`avgV g := (V.card : ℝ)⁻¹ * ∑ v ∈ V, g v`. Then
`(avgH (fun h => |avgV (fun v => (∏ j, f j h v) * B h v)|)) ^ (2 ^ m) ≤
  avgH (fun h⁰ => avgH (fun h¹ => |avgV (fun v => ∏ ω : Fin m → Bool, B (fun j => if ω j then h¹ j else h⁰ j) v)|))`. -/
theorem iterated_cauchy_schwarz_duplication {m : ℕ}
    (I : Fin m → Finset ℕ) (hI : ∀ j, (I j).Nonempty)
    (V : Finset ℕ) (hV : V.Nonempty)
    (f : Fin m → (Fin m → ℕ) → ℕ → ℝ)
    (hfindep : ∀ j h h' v, (∀ i ≠ j, h i = h' i) → f j h v = f j h' v)
    (hfbd : ∀ j h v, |f j h v| ≤ 1)
    (B : (Fin m → ℕ) → ℕ → ℝ) :
    let H := Fintype.piFinset I
    let cH : ℝ := (H.card : ℝ)
    let cV : ℝ := (V.card : ℝ)
    (cH⁻¹ * ∑ h ∈ H, |cV⁻¹ * ∑ v ∈ V, (∏ j : Fin m, f j h v) * B h v|) ^ (2 ^ m) ≤
      cH⁻¹ * ∑ h0 ∈ H, cH⁻¹ * ∑ h1 ∈ H,
        |cV⁻¹ * ∑ v ∈ V, ∏ ω : Fin m → Bool, B (fun j => if ω j then h1 j else h0 j) v| := by
  exact cs_induction V hV I hI f hfindep hfbd B

end SimplexParity
end
