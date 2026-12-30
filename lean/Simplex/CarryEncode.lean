-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Simplex.Defs
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory Finset BigOperators
namespace SimplexParity

/-- Counter state `r ∈ {0, ..., k}^k` with modulus `m = k + 1` (Section 3, reverse direction). -/
abbrev Counter (k : ℕ) := Fin k → Fin (k + 1)

/-- Uniform probability measure on `Counter k`. -/
def counterMeasure (k : ℕ) : Measure (Counter k) :=
  ((Fintype.card (Counter k) : ENNReal)⁻¹) • Measure.count

/-- Commuting carry map `B_j` on `X × Counter k`: advances counter `j` modulo `k + 1`
and applies `S j` to `x` precisely on wraparound from `k` to `0`. -/
def carryFun {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (j : Fin k) : X × Counter k → X × Counter k :=
  fun p =>
    let rj := p.2 j
    if h : rj.1 + 1 < k + 1 then
      (p.1, Function.update p.2 j ⟨rj.1 + 1, h⟩)
    else
      (S j p.1, Function.update p.2 j ⟨0, Nat.succ_pos k⟩)

/-- Inverse carry map `B_j⁻¹` on `X × Counter k`. -/
def carryInvFun {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (j : Fin k) : X × Counter k → X × Counter k :=
  fun p =>
    let rj := p.2 j
    if rj.1 = 0 then
      ((S j).symm p.1, Function.update p.2 j ⟨k, Nat.lt_succ_self k⟩)
    else
      (p.1, Function.update p.2 j ⟨rj.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) rj.2⟩)

private def nextDigit {k : ℕ} (u : Fin (k + 1)) : Fin (k + 1) :=
  if h : u.val + 1 < k + 1 then ⟨u.val + 1, h⟩ else 0

private def prevDigit {k : ℕ} (u : Fin (k + 1)) : Fin (k + 1) :=
  if u.val = 0 then ⟨k, Nat.lt_succ_self k⟩
  else ⟨u.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) u.isLt⟩

private theorem prev_next_digit {k : ℕ} (u : Fin (k + 1)) :
    prevDigit (nextDigit u) = u := by
  apply Fin.ext
  by_cases h : u.val + 1 < k + 1
  · simp [nextDigit, prevDigit, h]
  · have hu := u.isLt
    simp [nextDigit, prevDigit, h]
    <;> omega

private theorem next_prev_digit {k : ℕ} (u : Fin (k + 1)) :
    nextDigit (prevDigit u) = u := by
  apply Fin.ext
  by_cases h : u.val = 0
  · simp [prevDigit, nextDigit, h]
  · have hu := u.isLt
    have hh : u.val - 1 + 1 < k + 1 := by omega
    simp [prevDigit, nextDigit, h, hh]
    <;> omega

private def counterPerm {k : ℕ} (j : Fin k) : Equiv.Perm (Counter k) where
  toFun r := Function.update r j (nextDigit (r j))
  invFun r := Function.update r j (prevDigit (r j))
  left_inv r := by
    funext i
    by_cases h : i = j
    · subst i
      simp [prev_next_digit]
    · simp [Function.update_of_ne h]
  right_inv r := by
    funext i
    by_cases h : i = j
    · subst i
      simp [next_prev_digit]
    · simp [Function.update_of_ne h]

private theorem carry_pair {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (j : Fin k) (x : X) (r : Counter k) :
    carryFun S j (x, r) =
      (if (r j).val + 1 < k + 1 then x else S j x,
        Function.update r j (nextDigit (r j))) := by
  by_cases h : (r j).val + 1 < k + 1
  · simp [carryFun, nextDigit, h]
  · simp [carryFun, nextDigit, h]
    <;> rfl

private theorem carry_inv_pair {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (j : Fin k) (x : X) (r : Counter k) :
    carryInvFun S j (x, r) =
      (if (r j).val = 0 then (S j).symm x else x,
        Function.update r j (prevDigit (r j))) := by
  by_cases h : (r j).val = 0
  · simp [carryInvFun, prevDigit, h]
  · simp [carryInvFun, prevDigit, h]

theorem carryFun_left_inv {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (j : Fin k) :
    Function.LeftInverse (carryInvFun S j) (carryFun S j) := by
  rintro ⟨x, r⟩
  rw [carry_pair, carry_inv_pair]
  apply Prod.ext
  · simp only [Function.update_self]
    by_cases h : (r j).val + 1 < k + 1
    · simp [nextDigit, h]
    · simp [nextDigit, h]
  · exact (counterPerm j).symm_apply_apply r

theorem carryFun_right_inv {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (j : Fin k) :
    Function.RightInverse (carryInvFun S j) (carryFun S j) := by
  rintro ⟨x, r⟩
  rw [carry_inv_pair, carry_pair]
  apply Prod.ext
  · simp only [Function.update_self]
    by_cases h : (r j).val = 0
    · simp [prevDigit, h]
    · have hu := (r j).isLt
      have hh : (r j).val - 1 + 1 < k + 1 := by omega
      simp [prevDigit, h, hh]
  · exact (counterPerm j).apply_symm_apply r

private theorem measurable_counter_sections {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {k : ℕ}
    (F : X × Counter k → Y)
    (hF : ∀ r : Counter k, Measurable (fun x : X => F (x, r))) :
    Measurable F := by
  intro s hs
  have he : F ⁻¹' s =
      ⋃ r : Counter k,
        (Prod.fst ⁻¹' ((fun x : X => F (x, r)) ⁻¹' s)) ∩
          (Prod.snd ⁻¹' ({r} : Set (Counter k))) := by
    ext ⟨x, r⟩
    simp
  rw [he]
  exact MeasurableSet.iUnion fun r =>
    ((hs.preimage (hF r)).preimage measurable_fst).inter
      ((measurableSet_singleton r).preimage measurable_snd)

theorem carryFun_measurable {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (j : Fin k) :
    Measurable (carryFun S j) := by
  apply measurable_counter_sections
  intro r
  by_cases h : (r j).val + 1 < k + 1
  · simp only [carry_pair, if_pos h]
    exact measurable_id.prodMk measurable_const
  · simp only [carry_pair, if_neg h]
    exact (S j).measurable.prodMk measurable_const

theorem carryInvFun_measurable {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (j : Fin k) :
    Measurable (carryInvFun S j) := by
  apply measurable_counter_sections
  intro r
  by_cases h : (r j).val = 0
  · simp only [carry_inv_pair, if_pos h]
    exact (S j).symm.measurable.prodMk measurable_const
  · simp only [carry_inv_pair, if_neg h]
    exact measurable_id.prodMk measurable_const

/-- Measurable equivalence `B_j` on `X × Counter k`. -/
def carryEquiv {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (j : Fin k) : (X × Counter k) ≃ᵐ (X × Counter k) where
  toFun := carryFun S j
  invFun := carryInvFun S j
  left_inv := carryFun_left_inv S j
  right_inv := carryFun_right_inv S j
  measurable_toFun := carryFun_measurable S j
  measurable_invFun := carryInvFun_measurable S j

/-- Explicit greedy residue vector `r(s) ∈ {0, ..., k}^k` with coordinate sum `s`
for `0 ≤ s ≤ k^2`: fills earlier coordinates up to `k` before advancing. -/
def resVec (k s : ℕ) : Counter k :=
  fun j =>
    let rem := s - j.1 * k
    if h : rem < k + 1 then ⟨rem, h⟩ else ⟨k, Nat.lt_succ_self k⟩

/-- Polynomial coefficient `c_s` of `(1 - z) ∑_j (∏_{i ≠ j} (1 - z^{k+1} A_i)) f_j`
in characteristic 2 (Section 3, reverse direction). -/
def carryCoeff {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (f : Fin k → X → Bit) (s : ℕ) (x : X) : Bit :=
  ∑ j : Fin k, ∑ T ∈ (Finset.univ.erase j).powerset,
    if s = (k + 1) * T.card ∨ s = (k + 1) * T.card + 1 then
      f j (actZ S (fun i => if i ∈ T then 1 else 0) x)
    else 0

/-- Single binary observation on `X × Counter k`: evaluates `c_s(x)` when `r = resVec k s`
for some `s ≤ k^2` and `0` otherwise. -/
def carryObs {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (f : Fin k → X → Bit) (p : X × Counter k) : Bit :=
  let s := ∑ j : Fin k, (p.2 j).1
  if p.2 = resVec k s then carryCoeff S f s p.1 else 0

theorem counterMeasure_isProb (k : ℕ) : IsProbabilityMeasure (counterMeasure k) := by
  constructor
  have hu : (Measure.count : Measure (Counter k)) Set.univ =
      (Fintype.card (Counter k) : ENNReal) := by
    calc
      _ = ∫⁻ _ : Counter k, (1 : ENNReal) ∂Measure.count := by
        rw [lintegral_const, one_mul]
      _ = _ := by
        rw [lintegral_count, tsum_fintype]
        simp
  have hc : (Fintype.card (Counter k) : ENNReal) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [counterMeasure, Measure.smul_apply, smul_eq_mul, hu]
  exact ENNReal.inv_mul_cancel hc (ENNReal.natCast_ne_top _)

private theorem counter_integral_perm {k : ℕ} (e : Equiv.Perm (Counter k))
    (F : Counter k → ENNReal) :
    (∫⁻ r, F (e r) ∂counterMeasure k) = ∫⁻ r, F r ∂counterMeasure k := by
  rw [counterMeasure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_count, lintegral_count, tsum_fintype, tsum_fintype]
  rw [Equiv.sum_comp e F]

theorem carryEquiv_measurePreserving {k : ℕ} (sys : CommSystem k) (j : Fin k) :
    MeasurePreserving (carryEquiv sys.S j)
      (sys.μ.prod (counterMeasure k)) (sys.μ.prod (counterMeasure k)) := by
  letI : IsProbabilityMeasure (counterMeasure k) := counterMeasure_isProb k
  refine ⟨(carryEquiv sys.S j).measurable, ?_⟩
  ext E hE
  rw [Measure.map_apply (carryEquiv sys.S j).measurable hE]
  rw [Measure.prod_apply_symm (hE.preimage (carryEquiv sys.S j).measurable),
    Measure.prod_apply_symm hE]
  let F : Counter k → ENNReal :=
    fun r => sys.μ ((fun x : sys.X => (x, r)) ⁻¹' E)
  have he (r : Counter k) :
      sys.μ ((fun x : sys.X => (x, r)) ⁻¹' (carryEquiv sys.S j ⁻¹' E)) =
        F (counterPerm j r) := by
    change sys.μ {x : sys.X | carryFun sys.S j (x, r) ∈ E} = _
    by_cases h : (r j).val + 1 < k + 1
    · simp only [carry_pair, if_pos h]
      rfl
    · simp only [carry_pair, if_neg h]
      have hm : MeasurableSet
          ((fun x : sys.X => (x, counterPerm j r)) ⁻¹' E) :=
        hE.preimage (measurable_id.prodMk measurable_const)
      exact (sys.hmp j).measure_preimage hm.nullMeasurableSet
  simp only [he]
  exact counter_integral_perm (counterPerm j) F

private theorem counter_updates_comm {k : ℕ} (r : Counter k)
    (i j : Fin k) (h : i ≠ j) (u v : Fin (k + 1)) :
    Function.update (Function.update r j v) i u =
      Function.update (Function.update r i u) j v := by
  funext t
  by_cases hi : t = i
  · subst t
    simp [h]
  · by_cases hj : t = j
    · subst t
      simp [Ne.symm h]
    · simp [hi, hj]

theorem carryEquiv_comm {k : ℕ} (sys : CommSystem k) (i j : Fin k) (p : sys.X × Counter k) :
    carryEquiv sys.S i (carryEquiv sys.S j p) = carryEquiv sys.S j (carryEquiv sys.S i p) := by
  by_cases h : i = j
  · subst j
    rfl
  rcases p with ⟨x, r⟩
  change carryFun sys.S i (carryFun sys.S j (x, r)) =
    carryFun sys.S j (carryFun sys.S i (x, r))
  simp only [carry_pair, Function.update_of_ne h, Function.update_of_ne (Ne.symm h)]
  apply Prod.ext
  · by_cases hi : (r i).val + 1 < k + 1 <;>
      by_cases hj : (r j).val + 1 < k + 1 <;>
      simp [hi, hj, sys.hcomm i j x]
  · exact counter_updates_comm r i j h _ _

/-- The counter extension `(X × Counter k, μ ⊗ unif, carryEquiv S)` is a `CommSystem k`. -/
def carrySystem {k : ℕ} (sys : CommSystem k) : CommSystem k where
  X := sys.X × Counter k
  instMeas := inferInstance
  μ := sys.μ.prod (counterMeasure k)
  instProb := @Measure.prod.instIsProbabilityMeasure _ _ _ _ sys.μ (counterMeasure k)
    sys.instProb (counterMeasure_isProb k)
  S := carryEquiv sys.S
  hmp := carryEquiv_measurePreserving sys
  hcomm := carryEquiv_comm sys

private def walk {k : ℕ} (sys : CommSystem k) (g : Lat k)
    (L : List (Fin k)) (x : sys.X) : sys.X :=
  L.foldl (fun y j => (sys.S j : Equiv.Perm sys.X) ^ (g j) <| y) x

private theorem walk_cons {k : ℕ} (sys : CommSystem k) (g : Lat k)
    (j : Fin k) (L : List (Fin k)) (x : sys.X) :
    walk sys g (j :: L) x =
      walk sys g L (((sys.S j : Equiv.Perm sys.X) ^ (g j)) x) := rfl

private theorem perm_iterate_apply {X : Type*} (e : Equiv.Perm X) (n : ℕ) (x : X) :
    (e ^ n) x = e^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, Function.iterate_succ_apply, ih]

private theorem walk_commute_power {k : ℕ} (sys : CommSystem k) (g : Lat k)
    (i : Fin k) (n : ℤ) (L : List (Fin k)) (x : sys.X) :
    walk sys g L (((sys.S i : Equiv.Perm sys.X) ^ n) x) =
      ((sys.S i : Equiv.Perm sys.X) ^ n) (walk sys g L x) := by
  induction L generalizing x with
  | nil => rfl
  | cons j L ih =>
    have hc : Commute (sys.S j : Equiv.Perm sys.X) (sys.S i : Equiv.Perm sys.X) := by
      show (sys.S j : Equiv.Perm sys.X) * (sys.S i : Equiv.Perm sys.X) =
        (sys.S i : Equiv.Perm sys.X) * (sys.S j : Equiv.Perm sys.X)
      exact Equiv.ext (sys.hcomm j i)
    have hp : Commute ((sys.S j : Equiv.Perm sys.X) ^ (g j))
        ((sys.S i : Equiv.Perm sys.X) ^ n) :=
      (hc.zpow_left (g j)).zpow_right n
    have he :
        ((sys.S j : Equiv.Perm sys.X) ^ (g j))
            (((sys.S i : Equiv.Perm sys.X) ^ n) x) =
          ((sys.S i : Equiv.Perm sys.X) ^ n)
            (((sys.S j : Equiv.Perm sys.X) ^ (g j)) x) :=
      congrArg (fun e : Equiv.Perm sys.X => e x) hp.eq
    rw [walk_cons, walk_cons, he, ih]

private theorem walk_add {k : ℕ} (sys : CommSystem k) (g h : Lat k)
    (L : List (Fin k)) (x : sys.X) :
    walk sys (g + h) L x = walk sys g L (walk sys h L x) := by
  induction L generalizing x with
  | nil => rfl
  | cons j L ih =>
    rw [walk_cons, walk_cons, walk_cons, Pi.add_apply, zpow_add,
      Equiv.Perm.mul_apply, ih, walk_commute_power]

private theorem act_add {k : ℕ} (sys : CommSystem k) (g h : Lat k) (x : sys.X) :
    actZ sys.S (g + h) x = actZ sys.S g (actZ sys.S h x) :=
  walk_add sys g h (List.finRange k) x

private theorem power_measurePreserving {k : ℕ} (sys : CommSystem k)
    (j : Fin k) (n : ℤ) :
    MeasurePreserving (fun x => ((sys.S j : Equiv.Perm sys.X) ^ n) x) sys.μ sys.μ := by
  have hnat (e : sys.X ≃ᵐ sys.X) (he : MeasurePreserving e sys.μ sys.μ) (m : ℕ) :
      MeasurePreserving (fun x => ((e : Equiv.Perm sys.X) ^ m) x) sys.μ sys.μ := by
    simp only [perm_iterate_apply]
    exact he.iterate m
  cases n with
  | ofNat m =>
    change MeasurePreserving
      (fun x => ((sys.S j : Equiv.Perm sys.X) ^ (m : ℤ)) x) sys.μ sys.μ
    simp only [zpow_natCast]
    exact hnat (sys.S j) (sys.hmp j) m
  | negSucc m =>
    change MeasurePreserving
      (fun x => ((sys.S j : Equiv.Perm sys.X) ^ (-((m + 1 : ℕ) : ℤ))) x) sys.μ sys.μ
    simp only [zpow_neg, zpow_natCast, ← inv_pow]
    have hi : MeasurePreserving (sys.S j).symm sys.μ sys.μ := by
      refine ⟨(sys.S j).symm.measurable, ?_⟩
      calc
        sys.μ.map (sys.S j).symm =
            (sys.μ.map (sys.S j)).map (sys.S j).symm := by
              rw [(sys.hmp j).map_eq]
        _ = sys.μ := by
          rw [Measure.map_map (sys.S j).symm.measurable (sys.S j).measurable]
          have he : (sys.S j).symm ∘ (sys.S j) = id := by
            funext x
            simp
          rw [he, Measure.map_id]
    exact hnat (sys.S j).symm hi (m + 1)

private theorem walk_measurePreserving {k : ℕ} (sys : CommSystem k)
    (g : Lat k) (L : List (Fin k)) :
    MeasurePreserving (walk sys g L) sys.μ sys.μ := by
  induction L with
  | nil => exact MeasurePreserving.id sys.μ
  | cons j L ih =>
    exact ih.comp (power_measurePreserving sys j (g j))

private theorem act_measurePreserving {k : ℕ} (sys : CommSystem k) (g : Lat k) :
    MeasurePreserving (actZ sys.S g) sys.μ sys.μ :=
  walk_measurePreserving sys g (List.finRange k)

private def liftNat {k : ℕ} (a : Fin k → ℕ) : Lat k :=
  fun i => (a i : ℤ)

private theorem walk_nat_cons {k : ℕ} (sys : CommSystem k)
    (a : Fin k → ℕ) (j : Fin k) (L : List (Fin k)) (x : sys.X) :
    walk sys (liftNat a) (j :: L) x =
      walk sys (liftNat a) L ((sys.S j)^[a j] x) := by
  rw [walk_cons]
  simp only [liftNat, zpow_natCast, perm_iterate_apply]
  <;> rfl

private theorem update_twice {k : ℕ} (r : Counter k) (j : Fin k)
    (u v : Fin (k + 1)) :
    Function.update (Function.update r j u) j v = Function.update r j v := by
  funext i
  by_cases h : i = j
  · subst i
    simp
  · simp [h]

private theorem update_zero {k : ℕ} (r : Counter k) (j : Fin k)
    (h : r j = 0) : Function.update r j 0 = r := by
  funext i
  by_cases hi : i = j
  · subst i
    simp [h]
  · simp [hi]

private theorem carry_partial_cycle {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (j : Fin k) (x : X) (r : Counter k)
    (hr : r j = 0) (n : ℕ) (hn : n ≤ k) :
    (carryEquiv S j)^[n] (x, r) =
      (x, Function.update r j ⟨n, Nat.lt_succ_of_le hn⟩) := by
  induction n with
  | zero =>
    change (x, r) = (x, Function.update r j 0)
    rw [update_zero r j hr]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    change carryFun S j
      (x, Function.update r j ⟨n, Nat.lt_succ_of_le (by omega)⟩) = _
    rw [carry_pair, Function.update_self, update_twice]
    have h : n + 1 < k + 1 := by omega
    simp [nextDigit, h]

private theorem carry_full_cycle {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (j : Fin k) (x : X) (r : Counter k)
    (hr : r j = 0) :
    (carryEquiv S j)^[k + 1] (x, r) = (S j x, r) := by
  rw [Function.iterate_succ_apply', carry_partial_cycle S j x r hr k le_rfl]
  change carryFun S j (x, Function.update r j ⟨k, Nat.lt_succ_self k⟩) = _
  rw [carry_pair, Function.update_self, update_twice]
  simp [nextDigit, update_zero r j hr]

private theorem carry_cycles {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (j : Fin k) (x : X) (r : Counter k)
    (hr : r j = 0) (a : ℕ) :
    (carryEquiv S j)^[(k + 1) * a] (x, r) = ((S j)^[a] x, r) := by
  induction a generalizing x with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, carry_full_cycle S j x r hr,
      ih, Function.iterate_succ_apply]

private theorem carry_iterate {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (j : Fin k) (x : X) (r : Counter k)
    (hr : r j = 0) (a : ℕ) (u : Fin (k + 1)) :
    (carryEquiv S j)^[(k + 1) * a + u.val] (x, r) =
      ((S j)^[a] x, Function.update r j u) := by
  rw [Nat.add_comm ((k + 1) * a) u.val, Function.iterate_add_apply,
    carry_cycles S j x r hr]
  exact carry_partial_cycle S j _ r hr u.val (Nat.le_of_lt_succ u.isLt)

private def packIndex {k : ℕ} (a : Fin k → ℕ) (r : Counter k) : Fin k → ℕ :=
  fun i => (k + 1) * a i + (r i).val

private theorem walk_carry {k : ℕ} (sys : CommSystem k) (a : Fin k → ℕ)
    (r : Counter k) (L : List (Fin k)) (hL : L.Nodup)
    (x : sys.X) (q : Counter k)
    (hq : ∀ i, q i = if i ∈ L then 0 else r i) :
    walk (carrySystem sys) (liftNat (packIndex a r)) L (x, q) =
      (walk sys (liftNat a) L x, r) := by
  induction L generalizing x q with
  | nil =>
    have he : q = r := by
      funext i
      simpa using hq i
    subst q
    rfl
  | cons j L ih =>
    obtain ⟨hj, hL'⟩ := List.nodup_cons.mp hL
    have hqj : q j = 0 := by simpa using hq j
    rw [walk_nat_cons sys a j L x]
    refine (walk_nat_cons (carrySystem sys) (packIndex a r) j L (x, q)).trans ?_
    refine (congrArg
      (fun p : sys.X × Counter k =>
        walk (carrySystem sys) (liftNat (packIndex a r)) L p)
      (carry_iterate sys.S j x q hqj (a j) (r j))).trans ?_
    refine ih hL' ((sys.S j)^[a j] x) (Function.update q j (r j)) ?_
    intro i
    by_cases hi : i = j
    · subst i
      simp [hj]
    · simpa [hi] using hq i

private theorem act_carry {k : ℕ} (sys : CommSystem k) (a : Fin k → ℕ)
    (r : Counter k) (x : sys.X) :
    actZ (carryEquiv sys.S) (liftNat (packIndex a r)) (x, 0) =
      (actZ sys.S (liftNat a) x, r) := by
  exact walk_carry sys a r (List.finRange k) (List.nodup_finRange k) x 0
    (by intro i; simp)

private def axisIndex {k : ℕ} (j : Fin k) (n : ℕ) : Fin k → ℕ :=
  fun i => if i = j then n else 0

private theorem walk_axis {k : ℕ} (sys : CommSystem k) (j : Fin k) (n : ℕ)
    (L : List (Fin k)) (hL : L.Nodup) (x : sys.X) :
    walk sys (liftNat (axisIndex j n)) L x =
      if j ∈ L then (sys.S j)^[n] x else x := by
  induction L generalizing x with
  | nil => simp [walk]
  | cons i L ih =>
    obtain ⟨hi, hL'⟩ := List.nodup_cons.mp hL
    rw [walk_nat_cons, ih hL']
    by_cases h : i = j
    · subst i
      simp [axisIndex, hi]
    · simp [axisIndex, h, Ne.symm h]

private theorem act_axis {k : ℕ} (sys : CommSystem k) (j : Fin k) (n : ℕ)
    (x : sys.X) :
    actZ sys.S (liftNat (axisIndex j n)) x = (sys.S j)^[n] x := by
  change walk sys (liftNat (axisIndex j n)) (List.finRange k) x = _
  rw [walk_axis sys j n _ (List.nodup_finRange k)]
  simp

private theorem greedy_sum_aux (k s n : ℕ) :
    (∑ j : Fin n, min k (s - j.val * k)) + (s - n * k) = s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.succ_mul]
    omega

private theorem resVec_sum {k s : ℕ} (hs : s ≤ k * k) :
    (∑ j : Fin k, (resVec k s j).val) = s := by
  have he (j : Fin k) : (resVec k s j).val = min k (s - j.val * k) := by
    by_cases h : s - j.val * k < k + 1
    · simp [resVec, h, min_eq_right (show s - j.val * k ≤ k by omega)]
    · simp [resVec, h, min_eq_left (show k ≤ s - j.val * k by omega)]
  simp only [he]
  simpa [Nat.sub_eq_zero_of_le hs] using greedy_sum_aux k s k

private def indexMass {k : ℕ} (a : Fin k → ℕ) : ℕ :=
  ∑ i : Fin k, a i

private theorem mem_simplex_iff {k l : ℕ} (a : Fin k → ℕ) :
    a ∈ simplexSet k l ↔ indexMass a + k ≤ l := by
  constructor
  · intro ha
    exact (Finset.mem_filter.mp ha).2
  · intro ha
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ha⟩
    intro i
    have hi : a i ≤ indexMass a :=
      Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact Finset.mem_range.mpr (by omega)

private theorem digits_unique {k l a d : ℕ} (hd : d < k + 1)
    (he : (k + 1) * a + d = l) :
    l / (k + 1) = a ∧ l % (k + 1) = d := by
  have hm : l % (k + 1) < k + 1 := Nat.mod_lt _ (by omega)
  have hq := Nat.mod_add_div l (k + 1)
  have ha : l / (k + 1) = a := by
    rcases lt_trichotomy (l / (k + 1)) a with h | h | h
    · have hh := Nat.mul_le_mul_left (k + 1)
        (show l / (k + 1) + 1 ≤ a by omega)
      rw [Nat.mul_succ] at hh
      omega
    · exact h
    · have hh := Nat.mul_le_mul_left (k + 1)
        (show a + 1 ≤ l / (k + 1) by omega)
      rw [Nat.mul_succ] at hh
      omega
  rw [ha] at hq
  exact ⟨ha, by omega⟩

private def quotIndex {k : ℕ} (i : Fin k → ℕ) : Fin k → ℕ :=
  fun t => i t / (k + 1)

private def remIndex {k : ℕ} (i : Fin k → ℕ) : Counter k :=
  fun t => ⟨i t % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩

private theorem pack_split {k : ℕ} (i : Fin k → ℕ) :
    packIndex (quotIndex i) (remIndex i) = i := by
  funext t
  change (k + 1) * (i t / (k + 1)) + i t % (k + 1) = i t
  rw [Nat.add_comm, Nat.mod_add_div]

private theorem quot_pack {k : ℕ} (a : Fin k → ℕ) (r : Counter k) :
    quotIndex (packIndex a r) = a := by
  funext t
  exact (digits_unique (k := k) (a := a t) (r t).isLt rfl).1

private theorem rem_pack {k : ℕ} (a : Fin k → ℕ) (r : Counter k) :
    remIndex (packIndex a r) = r := by
  funext t
  apply Fin.ext
  exact (digits_unique (k := k) (a := a t) (r t).isLt rfl).2

private theorem mass_pack {k : ℕ} (a : Fin k → ℕ) (r : Counter k) :
    indexMass (packIndex a r) =
      (k + 1) * indexMass a + ∑ t : Fin k, (r t).val := by
  unfold indexMass packIndex
  rw [Finset.sum_add_distrib, Finset.mul_sum]

private def addSubset {k : ℕ} (T : Finset (Fin k)) (a : Fin k → ℕ) :
    Fin k → ℕ :=
  fun t => a t + if t ∈ T then 1 else 0

private def subSubset {k : ℕ} (T : Finset (Fin k)) (b : Fin k → ℕ) :
    Fin k → ℕ :=
  fun t => b t - if t ∈ T then 1 else 0

private def positiveCoords {k : ℕ} (b : Fin k → ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun t => 0 < b t

private theorem mass_addSubset {k : ℕ} (T : Finset (Fin k)) (a : Fin k → ℕ) :
    indexMass (addSubset T a) = indexMass a + T.card := by
  have hT : Finset.univ.filter (fun t : Fin k => t ∈ T) = T := by
    ext t
    simp
  unfold indexMass addSubset
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, hT]
  simp

private theorem addSubset_positive {k : ℕ} (T : Finset (Fin k)) (a : Fin k → ℕ) :
    T ⊆ positiveCoords (addSubset T a) := by
  intro t ht
  simp [positiveCoords, addSubset, ht]

private theorem sub_addSubset {k : ℕ} (T : Finset (Fin k)) (a : Fin k → ℕ) :
    subSubset T (addSubset T a) = a := by
  funext t
  simp [subSubset, addSubset]

private theorem add_subSubset {k : ℕ} (T : Finset (Fin k)) (b : Fin k → ℕ)
    (h : T ⊆ positiveCoords b) :
    addSubset T (subSubset T b) = b := by
  funext t
  by_cases ht : t ∈ T
  · have hp : 0 < b t := (Finset.mem_filter.mp (h ht)).2
    simp [addSubset, subSubset, ht]
    <;> omega
  · simp [addSubset, subSubset, ht]

private theorem subset_degree_bound {k : ℕ} (j : Fin k) (T : Finset (Fin k))
    (hT : T ∈ (Finset.univ.erase j).powerset) :
    (k + 1) * T.card + 1 ≤ k * k := by
  have hc := Finset.card_le_card (Finset.mem_powerset.mp hT)
  have hk : 0 < k := Nat.zero_lt_of_lt j.isLt
  have he : (Finset.univ.erase j).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j)]
    simp
  rw [he] at hc
  have hh := Nat.mul_le_mul_left (k + 1)
    (show T.card + 1 ≤ k by omega)
  rw [Nat.mul_succ, Nat.add_mul k 1 k, Nat.one_mul] at hh
  omega

private theorem layer_mass {k d : ℕ} (T : Finset (Fin k))
    (hd : (k + 1) * T.card + d ≤ k * k) (a : Fin k → ℕ) :
    indexMass (packIndex a (resVec k ((k + 1) * T.card + d))) + k =
      (k + 1) * indexMass (addSubset T a) + d + k := by
  rw [mass_pack, resVec_sum hd, mass_addSubset, Nat.mul_add]
  omega

private theorem sum_layer {k l d : ℕ} (T : Finset (Fin k))
    (hd : (k + 1) * T.card + d ≤ k * k) (F : (Fin k → ℕ) → Bit) :
    (∑ i ∈ simplexSet k l,
      if remIndex i = resVec k ((k + 1) * T.card + d) then
        F (addSubset T (quotIndex i)) else 0) =
    ∑ b ∈ simplexSet k l,
      if T ⊆ positiveCoords b ∧ (k + 1) * indexMass b + d + k ≤ l then
        F b else 0 := by
  let r := resVec k ((k + 1) * T.card + d)
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij'
    (fun i _ => addSubset T (quotIndex i))
    (fun b _ => packIndex (subSubset T b) r) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi, hir⟩ := Finset.mem_filter.mp hi
    have hi' := (mem_simplex_iff i).mp hi
    have he := layer_mass T hd (quotIndex i)
    rw [← hir, pack_split] at he
    have hb : (k + 1) * indexMass (addSubset T (quotIndex i)) + d + k ≤ l := by
      omega
    have hm : indexMass (addSubset T (quotIndex i)) ≤
        (k + 1) * indexMass (addSubset T (quotIndex i)) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    exact Finset.mem_filter.mpr
      ⟨(mem_simplex_iff _).mpr (by omega), addSubset_positive T _, hb⟩
  · intro b hb
    obtain ⟨_, hT, hb'⟩ := Finset.mem_filter.mp hb
    refine Finset.mem_filter.mpr ⟨(mem_simplex_iff _).mpr ?_, rem_pack _ _⟩
    have he := layer_mass T hd (subSubset T b)
    rw [add_subSubset T b hT] at he
    change indexMass (packIndex (subSubset T b)
      (resVec k ((k + 1) * T.card + d))) + k ≤ l
    omega
  · intro i hi
    have hir := (Finset.mem_filter.mp hi).2
    change packIndex (subSubset T (addSubset T (quotIndex i))) r = i
    rw [sub_addSubset]
    change packIndex (quotIndex i) (resVec k ((k + 1) * T.card + d)) = i
    rw [← hir, pack_split]
  · intro b hb
    have hT := (Finset.mem_filter.mp hb).2.1
    rw [quot_pack, add_subSubset T b hT]
  · intro i _
    rfl

private theorem paired_layer_sum {k l : ℕ} (T : Finset (Fin k))
    (hd : (k + 1) * T.card + 1 ≤ k * k) (F : (Fin k → ℕ) → Bit) :
    (∑ i ∈ simplexSet k l,
      ((if remIndex i = resVec k ((k + 1) * T.card) then
          F (addSubset T (quotIndex i)) else 0) +
       (if remIndex i = resVec k ((k + 1) * T.card + 1) then
          F (addSubset T (quotIndex i)) else 0))) =
    ∑ b ∈ simplexSet k l,
      if T ⊆ positiveCoords b ∧ (k + 1) * indexMass b + k = l then F b else 0 := by
  have h0 := sum_layer (l := l) (d := 0) T (by omega) F
  simp only [Nat.add_zero] at h0
  rw [Finset.sum_add_distrib, h0, sum_layer (l := l) (d := 1) T hd F,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hT : T ⊆ positiveCoords b
  · by_cases h : (k + 1) * indexMass b + k = l
    · have h₀ : (k + 1) * indexMass b + k ≤ l := by omega
      have h₁ : ¬ (k + 1) * indexMass b + 1 + k ≤ l := by omega
      simp [hT, h, h₀, h₁]
    · by_cases h₀ : (k + 1) * indexMass b + k ≤ l
      · have h₁ : (k + 1) * indexMass b + 1 + k ≤ l := by omega
        simp [hT, h, h₀, h₁, Bit.add_self]
      · have h₁ : ¬ (k + 1) * indexMass b + 1 + k ≤ l := by omega
        simp [hT, h, h₀, h₁]
  · simp [hT]

private theorem sum_constant_powerset {k : ℕ} (U : Finset (Fin k)) (y : Bit) :
    (∑ _T ∈ U.powerset, y) = if U = ∅ then y else 0 := by
  by_cases h : U = ∅
  · subst U
    simp
  · rw [if_neg h, Finset.sum_const, Finset.card_powerset]
    have hc : U.card ≠ 0 :=
      Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr h)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hc
    rw [hn, pow_succ, mul_smul, two_smul, Bit.add_self, smul_zero]

private theorem cancel_subsets {k : ℕ} (j : Fin k) (b : Fin k → ℕ)
    (p : Prop) [Decidable p] (y : Bit) :
    (∑ T ∈ (Finset.univ.erase j).powerset,
      if T ⊆ positiveCoords b ∧ p then y else 0) =
      if (∀ i, i ≠ j → b i = 0) ∧ p then y else 0 := by
  classical
  let U := (Finset.univ.erase j) ∩ positiveCoords b
  have hu : U = ∅ ↔ ∀ i, i ≠ j → b i = 0 := by
    constructor
    · intro h i hi
      by_contra hb
      have hm : i ∈ U := by
        simp [U, positiveCoords, hi, Nat.pos_of_ne_zero hb]
      rw [h] at hm
      exact Finset.notMem_empty i hm
    · intro h
      ext i
      by_cases hi : i = j
      · subst i
        simp [U]
      · simp [U, positiveCoords, hi, h i hi]
  have hf :
      ((Finset.univ.erase j).powerset.filter fun T => T ⊆ positiveCoords b) =
        U.powerset := by
    ext T
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset]
    constructor
    · rintro ⟨h₁, h₂⟩ i hi
      exact Finset.mem_inter.mpr ⟨h₁ hi, h₂ hi⟩
    · intro h
      exact ⟨fun i hi => (Finset.mem_inter.mp (h hi)).1,
        fun i hi => (Finset.mem_inter.mp (h hi)).2⟩
  by_cases hp : p
  · simp only [hp, and_true]
    rw [← Finset.sum_filter, hf, sum_constant_powerset]
    by_cases h : U = ∅
    · rw [if_pos h, if_pos (hu.mp h)]
    · rw [if_neg h, if_neg (mt hu.mpr h)]
  · simp [hp]

private theorem axis_mass {k : ℕ} (j : Fin k) (n : ℕ) :
    indexMass (axisIndex j n) = n := by
  simp [indexMass, axisIndex]

private theorem equal_axis {k : ℕ} (j : Fin k) (b : Fin k → ℕ)
    (h : ∀ i, i ≠ j → b i = 0) :
    b = axisIndex j (indexMass b) := by
  have hm : indexMass b = b j := by
    unfold indexMass
    rw [Finset.sum_eq_single j]
    · intro i _ hi
      exact h i hi
    · simp
  rw [hm]
  funext i
  by_cases hi : i = j
  · subst i
    simp [axisIndex]
  · simp [axisIndex, hi, h i hi]

private theorem axis_sum {k l : ℕ} (j : Fin k) (F : (Fin k → ℕ) → Bit) :
    (∑ b ∈ simplexSet k l,
      if (∀ i, i ≠ j → b i = 0) ∧ (k + 1) * indexMass b + k = l
      then F b else 0) =
      if l % (k + 1) = k then F (axisIndex j (l / (k + 1))) else 0 := by
  classical
  have hu (b : Fin k → ℕ)
      (h : (∀ i, i ≠ j → b i = 0) ∧ (k + 1) * indexMass b + k = l) :
      b = axisIndex j (l / (k + 1)) ∧ l % (k + 1) = k := by
    have hd := digits_unique (k := k) (Nat.lt_succ_self k) h.2
    rw [hd.1]
    exact ⟨equal_axis j b h.1, hd.2⟩
  by_cases hm : l % (k + 1) = k
  · have he : (k + 1) * (l / (k + 1)) + k = l := by
      have h := Nat.mod_add_div l (k + 1)
      omega
    have ha : axisIndex j (l / (k + 1)) ∈ simplexSet k l := by
      rw [mem_simplex_iff, axis_mass]
      have hle : l / (k + 1) ≤ (k + 1) * (l / (k + 1)) := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      omega
    rw [if_pos hm, Finset.sum_eq_single_of_mem _ ha]
    · have hh : ∀ i, i ≠ j → axisIndex j (l / (k + 1)) i = 0 := by
        intro i hi
        simp [axisIndex, hi]
      rw [if_pos ⟨hh, by rw [axis_mass, he]⟩]
    · intro b _ hb
      exact if_neg fun h => hb (hu b h).1
  · rw [if_neg hm]
    apply Finset.sum_eq_zero
    intro b _
    exact if_neg fun h => hm (hu b h).2

private theorem if_sum_bit {α : Type*} (p : Prop) [Decidable p]
    (s : Finset α) (F : α → Bit) :
    (if p then ∑ i ∈ s, F i else 0) =
      ∑ i ∈ s, if p then F i else 0 := by
  by_cases h : p <;> simp [h]

private theorem select_residues {k s : ℕ} (r : Counter k) (h : s + 1 ≤ k * k)
    (y : Bit) :
    (if r = resVec k (∑ i : Fin k, (r i).val) then
      (if (∑ i : Fin k, (r i).val) = s ∨
          (∑ i : Fin k, (r i).val) = s + 1 then y else 0)
      else 0) =
      (if r = resVec k s then y else 0) +
      (if r = resVec k (s + 1) then y else 0) := by
  have h₀ : (∑ i : Fin k, (resVec k s i).val) = s :=
    resVec_sum (by omega)
  have h₁ := resVec_sum h
  by_cases e₀ : r = resVec k s
  · have he : (∑ i : Fin k, (r i).val) = s := by rw [e₀, h₀]
    have e₁ : r ≠ resVec k (s + 1) := by
      intro he'
      rw [he', h₁] at he
      omega
    rw [he, if_pos e₀, if_pos (Or.inl rfl), if_pos e₀, if_neg e₁, add_zero]
  · by_cases e₁ : r = resVec k (s + 1)
    · have he : (∑ i : Fin k, (r i).val) = s + 1 := by rw [e₁, h₁]
      rw [he, if_pos e₁, if_pos (Or.inr rfl), if_neg e₀, if_pos e₁, zero_add]
    · rw [if_neg e₀, if_neg e₁, add_zero]
      by_cases he : r = resVec k (∑ i : Fin k, (r i).val)
      · rw [if_pos he]
        apply if_neg
        rintro (h' | h')
        · rw [h'] at he
          exact e₀ he
        · rw [h'] at he
          exact e₁ he
      · rw [if_neg he]

private theorem act_addSubset {k : ℕ} (sys : CommSystem k) (T : Finset (Fin k))
    (a : Fin k → ℕ) (x : sys.X) :
    actZ sys.S (fun i => if i ∈ T then 1 else 0) (actZ sys.S (liftNat a) x) =
      actZ sys.S (liftNat (addSubset T a)) x := by
  rw [← act_add]
  have he : (fun i => if i ∈ T then (1 : ℤ) else 0) + liftNat a =
      liftNat (addSubset T a) := by
    funext i
    by_cases hi : i ∈ T <;> simp [liftNat, addSubset, hi, add_comm]
  rw [he]

private def baseValue {k : ℕ} (sys : CommSystem k) (f : Fin k → sys.X → Bit)
    (x : sys.X) (j : Fin k) (b : Fin k → ℕ) : Bit :=
  f j (actZ sys.S (liftNat b) x)

private def layerValue {k : ℕ} (T : Finset (Fin k)) (F : (Fin k → ℕ) → Bit)
    (i : Fin k → ℕ) : Bit :=
  (if remIndex i = resVec k ((k + 1) * T.card) then
    F (addSubset T (quotIndex i)) else 0) +
  (if remIndex i = resVec k ((k + 1) * T.card + 1) then
    F (addSubset T (quotIndex i)) else 0)

private theorem carry_entry {k : ℕ} (sys : CommSystem k)
    (f : Fin k → sys.X → Bit) (x : sys.X) (i : Fin k → ℕ) :
    orbitArray (carryEquiv sys.S) (carryObs sys.S f) (x, 0) (liftNat i) =
      ∑ j : Fin k, ∑ T ∈ (Finset.univ.erase j).powerset,
        layerValue T (baseValue sys f x j) i := by
  have ho := act_carry sys (quotIndex i) (remIndex i) x
  rw [pack_split] at ho
  unfold orbitArray
  rw [ho]
  simp only [carryObs, carryCoeff]
  rw [if_sum_bit]
  apply Finset.sum_congr rfl
  intro j _
  rw [if_sum_bit]
  apply Finset.sum_congr rfl
  intro T hT
  rw [act_addSubset]
  exact select_residues (remIndex i) (subset_degree_bound j T hT)
    (baseValue sys f x j (addSubset T (quotIndex i)))

private theorem sum_layers_for_coordinate {k l : ℕ} (j : Fin k)
    (F : (Fin k → ℕ) → Bit) :
    (∑ T ∈ (Finset.univ.erase j).powerset,
      ∑ i ∈ simplexSet k l, layerValue T F i) =
      if l % (k + 1) = k then F (axisIndex j (l / (k + 1))) else 0 := by
  calc
    _ = ∑ T ∈ (Finset.univ.erase j).powerset, ∑ b ∈ simplexSet k l,
          if T ⊆ positiveCoords b ∧ (k + 1) * indexMass b + k = l then F b else 0 := by
            apply Finset.sum_congr rfl
            intro T hT
            exact paired_layer_sum T (subset_degree_bound j T hT) F
    _ = ∑ b ∈ simplexSet k l,
          if (∀ i, i ≠ j → b i = 0) ∧ (k + 1) * indexMass b + k = l
            then F b else 0 := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro b _
            exact cancel_subsets j b _ (F b)
    _ = _ := axis_sum j F

/-- Exact simplex parity encoding at zero initial counters (Section 3):
at `l = (k + 1) * n + k`, `L_l(w) = ∑_j f_j(S_j^n x)`, and at all other `l`, `L_l(w) = 0`. -/
theorem carry_simplexParity {k : ℕ} (hk : 1 ≤ k) (sys : CommSystem k)
    (f : Fin k → sys.X → Bit) (x : sys.X) (l : ℕ) :
    simplexParity k l (orbitArray (carryEquiv sys.S) (carryObs sys.S f) (x, 0)) =
      if l % (k + 1) = k then
        ∑ j : Fin k, f j ((sys.S j)^[l / (k + 1)] x)
      else 0 := by
  change (∑ i ∈ simplexSet k l,
    orbitArray (carryEquiv sys.S) (carryObs sys.S f) (x, 0) (liftNat i)) = _
  simp only [carry_entry]
  rw [Finset.sum_comm, if_sum_bit]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm, sum_layers_for_coordinate]
  simp only [baseValue, act_axis]

private theorem measurable_bit_sum {X : Type*} [MeasurableSpace X]
    {α : Type*} (s : Finset α) (F : α → X → Bit)
    (hF : ∀ i ∈ s, Measurable (F i)) :
    Measurable (fun x => ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact measurable_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hm : Measurable (fun p : Bit × Bit => p.1 + p.2) :=
      measurable_of_countable _
    exact hm.comp ((hF i (Finset.mem_insert_self _ _)).prodMk
      (ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))))

private theorem carryCoeff_measurable {k : ℕ} (sys : CommSystem k)
    (f : Fin k → sys.X → Bit) (hf : ∀ j, Measurable (f j)) (s : ℕ) :
    Measurable (carryCoeff sys.S f s) := by
  unfold carryCoeff
  apply measurable_bit_sum
  intro j _
  apply measurable_bit_sum
  intro T _
  by_cases h : s = (k + 1) * T.card ∨ s = (k + 1) * T.card + 1
  · simp only [if_pos h]
    exact (hf j).comp (act_measurePreserving sys _).measurable
  · simp only [if_neg h]
    exact measurable_const

private theorem carryObs_measurable {k : ℕ} (sys : CommSystem k)
    (f : Fin k → sys.X → Bit) (hf : ∀ j, Measurable (f j)) :
    Measurable (carryObs sys.S f) := by
  apply measurable_counter_sections
  intro r
  by_cases h : r = resVec k (∑ j : Fin k, (r j).val)
  · simp only [carryObs, if_pos h]
    exact carryCoeff_measurable sys f hf _
  · simp only [carryObs, if_neg h]
    exact measurable_const

private theorem orbit_measurable {k : ℕ} (sys : CommSystem k)
    (c : sys.X → Bit) (hc : Measurable c) :
    Measurable (orbitArray sys.S c) := by
  apply measurable_pi_lambda
  intro i
  exact hc.comp (act_measurePreserving sys i).measurable

private theorem orbit_stationary {k : ℕ} (sys : CommSystem k)
    (c : sys.X → Bit) (hc : Measurable c) :
    IsStationary k (sys.μ.map (orbitArray sys.S c)) := by
  let Φ := orbitArray sys.S c
  have hΦ : Measurable Φ := orbit_measurable sys c hc
  constructor
  · constructor
    rw [Measure.map_apply hΦ MeasurableSet.univ, Set.preimage_univ, measure_univ]
  · intro g
    have hs : Measurable (shift g) := by
      apply measurable_pi_lambda
      intro i
      change Measurable (fun w : BinField k => w (i + g))
      exact measurable_pi_apply (i + g)
    have he : shift g ∘ Φ = Φ ∘ actZ sys.S g := by
      funext x i
      change c (actZ sys.S (i + g) x) = c (actZ sys.S i (actZ sys.S g x))
      rw [act_add]
    refine ⟨hs, ?_⟩
    change (sys.μ.map Φ).map (shift g) = sys.μ.map Φ
    rw [Measure.map_map hs hΦ, he,
      ← Measure.map_map hΦ (act_measurePreserving sys g).measurable,
      (act_measurePreserving sys g).map_eq]

private theorem counter_singleton_ne_zero {k : ℕ} (r : Counter k) :
    counterMeasure k {r} ≠ 0 := by
  rw [counterMeasure, Measure.smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

private theorem ae_at_zero_counter {k : ℕ} (sys : CommSystem k)
    (P : sys.X × Counter k → Prop)
    (h : ∀ᵐ p ∂sys.μ.prod (counterMeasure k), P p) :
    ∀ᵐ x ∂sys.μ, P (x, 0) := by
  letI : IsProbabilityMeasure (counterMeasure k) := counterMeasure_isProb k
  have h' : ∀ᵐ x ∂sys.μ, ∀ᵐ r ∂counterMeasure k, P (x, r) :=
    Measure.ae_ae_of_ae_prod h
  filter_upwards [h'] with x hx
  by_contra hp
  have hz : counterMeasure k {r | ¬ P (x, r)} = 0 := hx
  apply counter_singleton_ne_zero (0 : Counter k)
  apply measure_mono_null _ hz
  intro r hr
  have he : r = 0 := hr
  subst r
  exact hp

private theorem bitSign_zero : bitSign 0 = 1 := by
  simp [bitSign]

private theorem bitSign_add (a b : Bit) :
    bitSign (a + b) = bitSign a * bitSign b := by
  have h : (1 : Bit) ≠ 0 := by decide
  rcases Bit.eq_zero_or_one a with rfl | rfl <;>
    rcases Bit.eq_zero_or_one b with rfl | rfl <;>
    simp [bitSign, Bit.add_self, h]

private theorem bitSign_sum {α : Type*} (s : Finset α) (F : α → Bit) :
    bitSign (∑ i ∈ s, F i) = ∏ i ∈ s, bitSign (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bitSign_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, bitSign_add, ih]

private theorem sparse_sum {k : ℕ} (hk : 1 ≤ k) (u : ℕ → ℝ) (N : ℕ) :
    (∑ l ∈ Finset.Icc 1 ((k + 1) * N + k),
      if l % (k + 1) = k then u (l / (k + 1)) else 1) =
      (((k + 1) * N + k : ℕ) : ℝ) +
        ((u 0 - 1) + ((∑ n ∈ Finset.Icc 1 N, u n) - (N : ℝ))) := by
  let M := (k + 1) * N + k
  have hsplit (l : ℕ) :
      (if l % (k + 1) = k then u (l / (k + 1)) else 1) =
        1 + (if l % (k + 1) = k then u (l / (k + 1)) - 1 else 0) := by
    by_cases h : l % (k + 1) = k
    · rw [if_pos h, if_pos h]
      ring
    · simp [h]
  have hsum :
      (∑ l ∈ Finset.Icc 1 M,
        if l % (k + 1) = k then u (l / (k + 1)) - 1 else 0) =
        ∑ n ∈ Finset.Icc 0 N, (u n - 1) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij'
      (fun l _ => l / (k + 1))
      (fun n _ => (k + 1) * n + k) ?_ ?_ ?_ ?_ ?_
    · intro l hl
      obtain ⟨hl, hm⟩ := Finset.mem_filter.mp hl
      obtain ⟨_, hl⟩ := Finset.mem_Icc.mp hl
      refine Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩
      have hd := Nat.mod_add_div l (k + 1)
      change l ≤ (k + 1) * N + k at hl
      by_contra hn
      have hh := Nat.mul_le_mul_left (k + 1)
        (show N + 1 ≤ l / (k + 1) by omega)
      rw [Nat.mul_succ] at hh
      omega
    · intro n hn
      have hn' := (Finset.mem_Icc.mp hn).2
      have hle := Nat.mul_le_mul_left (k + 1) hn'
      have hd := digits_unique (k := k) (a := n) (Nat.lt_succ_self k) rfl
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, hd.2⟩
      exact Nat.add_le_add_right hle k
    · intro l hl
      have hm := (Finset.mem_filter.mp hl).2
      have hd := Nat.mod_add_div l (k + 1)
      omega
    · intro n _
      exact (digits_unique (k := k) (a := n) (Nat.lt_succ_self k) rfl).1
    · intro l _
      rfl
  have hcard (m : ℕ) : (∑ _i ∈ Finset.Icc 1 m, (1 : ℝ)) = (m : ℝ) := by
    simp [Nat.card_Icc]
  have hi : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hz : 0 ∉ Finset.Icc 1 N := by simp
  change (∑ l ∈ Finset.Icc 1 M,
    if l % (k + 1) = k then u (l / (k + 1)) else 1) = _
  simp only [hsplit]
  rw [Finset.sum_add_distrib, hcard, hsum, hi, Finset.sum_insert hz,
    Finset.sum_sub_distrib, hcard]

private theorem sparse_average_identity {k : ℕ} (hk : 1 ≤ k)
    (u : ℕ → ℝ) (N : ℕ) (hN : 0 < N) :
    ((((k : ℝ) + 1) + (k : ℝ) / N) *
      ((1 / (((k + 1) * N + k : ℕ) : ℝ)) *
        (∑ l ∈ Finset.Icc 1 ((k + 1) * N + k),
          if l % (k + 1) = k then u (l / (k + 1)) else 1) - 1)
      + 1 - (u 0 - 1) / N) =
    (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, u n := by
  rw [sparse_sum hk]
  push_cast
  have hn : (N : ℝ) ≠ 0 := by positivity
  have hm : ((k : ℝ) + 1) * N + k ≠ 0 := by positivity
  field_simp
  <;> ring

private theorem sparse_average_limit {k : ℕ} (hk : 1 ≤ k)
    (u : ℕ → ℝ) (L : ℝ)
    (hL : Tendsto (fun M : ℕ =>
      (1 / (M : ℝ)) * ∑ l ∈ Finset.Icc 1 M,
        if l % (k + 1) = k then u (l / (k + 1)) else 1) atTop (𝓝 L)) :
    ∃ A : ℝ, Tendsto (fun N : ℕ =>
      (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, u n) atTop (𝓝 A) := by
  have hi : Tendsto (fun N : ℕ => (k + 1) * N + k) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with N hN
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hz (c : ℝ) : Tendsto (fun N : ℕ => c / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hm := hL.comp hi
  have hfactor : Tendsto (fun N : ℕ => ((k : ℝ) + 1) + (k : ℝ) / N)
      atTop (𝓝 (((k : ℝ) + 1) + 0)) :=
    tendsto_const_nhds.add (hz k)
  have hfinal :=
    ((hfactor.mul (hm.sub (tendsto_const_nhds (x := (1 : ℝ))))).add
      (tendsto_const_nhds (x := (1 : ℝ)))).sub (hz (u 0 - 1))
  refine ⟨_, hfinal.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact sparse_average_identity hk u N hN

private theorem decode_simplex_limit {k : ℕ} (hk : 1 ≤ k) (sys : CommSystem k)
    (f : Fin k → sys.X → Bit) (x : sys.X)
    (h : ∃ L : ℝ, Tendsto (fun N =>
      simplexAvg k N (orbitArray (carryEquiv sys.S) (carryObs sys.S f) (x, 0)))
        atTop (𝓝 L)) :
    ∃ A : ℝ, Tendsto (fun N =>
      multiAvg sys.S (fun j y => bitSign (f j y)) N x) atTop (𝓝 A) := by
  let u : ℕ → ℝ := fun n => ∏ j : Fin k, bitSign (f j ((sys.S j)^[n] x))
  obtain ⟨L, hL⟩ := h
  have he (l : ℕ) :
      bitSign (simplexParity k l
        (orbitArray (carryEquiv sys.S) (carryObs sys.S f) (x, 0))) =
        if l % (k + 1) = k then u (l / (k + 1)) else 1 := by
    rw [carry_simplexParity hk sys f x l]
    by_cases hl : l % (k + 1) = k
    · rw [if_pos hl, if_pos hl, bitSign_sum]
    · rw [if_neg hl, if_neg hl, bitSign_zero]
  simp only [simplexAvg, he] at hL
  exact sparse_average_limit hk u L hL

/-- Reverse direction of Theorem 3.1:
if every stationary binary field has a.e. converging simplex averages, then `P_k` holds
for all binary sign observations (and hence for all bounded measurable functions). -/
theorem binary_signs_of_stationary_simplex {k : ℕ} (hk : 1 ≤ k)
    (hstat : ∀ ν : Measure (BinField k), IsStationary k ν → ConvergesAE ν (simplexAvg k)) :
    ∀ (sys : CommSystem k) (f : Fin k → sys.X → Bit),
      (∀ j : Fin k, Measurable (f j)) →
      ConvergesAE sys.μ (multiAvg sys.S (fun j x => bitSign (f j x))) := by
  intro sys f hf
  let extSys := carrySystem sys
  let c : extSys.X → Bit := carryObs sys.S f
  let Φ := orbitArray extSys.S c
  have hc : Measurable c := carryObs_measurable sys f hf
  have hΦ : Measurable Φ := orbit_measurable extSys c hc
  have hν : IsStationary k (extSys.μ.map Φ) := orbit_stationary extSys c hc
  have hconv := hstat (extSys.μ.map Φ) hν
  unfold ConvergesAE at hconv
  have hp : ∀ᵐ p ∂extSys.μ,
      ∃ L : ℝ, Tendsto (fun N => simplexAvg k N (Φ p)) atTop (𝓝 L) :=
    ae_of_ae_map hΦ.aemeasurable hconv
  have hzero := ae_at_zero_counter sys
    (fun p => ∃ L : ℝ, Tendsto (fun N => simplexAvg k N (Φ p)) atTop (𝓝 L)) hp
  unfold ConvergesAE
  filter_upwards [hzero] with x hx
  exact decode_simplex_limit hk sys f x hx

end SimplexParity
end
