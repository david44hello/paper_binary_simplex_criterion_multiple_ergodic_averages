-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Simplex.CondEntropy
public import Simplex.RankAndDigits
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory Finset BigOperators
namespace SimplexParity

/-- Condition (4.1) of Section 4.1: for every finite measurable partition `β : X → Fin N`
and every admissible sparse digit sequence `D`, `H(⋁_{s ∈ F_p} S^s β) / |F_p| → 0`. -/
def SparsePartitionZeroEntropy {X : Type*} [MeasurableSpace X] {k : ℕ}
    (μ : Measure X) (S : Fin k → X ≃ᵐ X) : Prop :=
  ∀ (N : ℕ) (β : X → Fin N), (∀ a : Fin N, MeasurableSet (β ⁻¹' {a})) →
    ∀ D : ℕ → Finset (Lat k), AdmissibleDigits k D →
      Tendsto (fun p : ℕ =>
        shannonEntropy μ (joinObs S (digitSumSet D p) β) / ((digitSumSet D p).card : ℝ))
        atTop (𝓝 0)

/-- Condition (4.2) of Section 4.1: for every `ε > 0`, a single finite measurable partition
`β : X → Fin N` predicts `T^{⌊A s⌋} α` from `S^s β ∨ m` uniformly in `s ∈ ℤ^k` with
conditional entropy `< ε`. -/
def UniformSitePrediction {X : Type*} [m₀ : MeasurableSpace X] {d k : ℕ}
    (μ : Measure X) (S : Fin k → X ≃ᵐ X) (T : Fin d → X ≃ᵐ X)
    (m : MeasurableSpace X) (A : Matrix (Fin d) (Fin k) ℝ)
    {M : ℕ} (α : X → Fin M) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (N : ℕ) (β : X → Fin N), (∀ a : Fin N, MeasurableSet[m₀] (β ⁻¹' {a})) ∧
      ∀ s : Lat k,
        condEntropySubalg μ (MeasurableSpace.comap (fun x => β (@actZ X m₀ k S s x)) ⊤ ⊔ m)
          (fun x => α (@actZ X m₀ d T (floorProj A s) x)) < ε

private lemma probability_nonempty {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] : Nonempty X := by
  by_contra h
  have he : (Set.univ : Set X) = ∅ := by
    ext x
    exact False.elim (h ⟨x⟩)
  have hu : μ Set.univ = 1 := measure_univ
  rw [he, measure_empty] at hu
  exact zero_ne_one hu

private lemma fibers_measurable {X B : Type*} [MeasurableSpace X]
    [MeasurableSpace B] [Countable B] (f : X → B)
    (hf : ∀ b, MeasurableSet (f ⁻¹' {b})) : Measurable f := by
  intro s _
  have he : f ⁻¹' s = ⋃ b : s, f ⁻¹' {b.1} := by
    ext x
    simp
  rw [he]
  exact MeasurableSet.iUnion fun b => hf b.1

private lemma fibers_comap_le {X B : Type*} [m₀ : MeasurableSpace X]
    [Countable B] (f : X → B) (hf : ∀ b, MeasurableSet (f ⁻¹' {b})) :
    MeasurableSpace.comap f ⊤ ≤ m₀ := by
  intro s hs
  obtain ⟨t, _, rfl⟩ := hs
  have he : f ⁻¹' t = ⋃ b : t, f ⁻¹' {b.1} := by
    ext x
    simp
  rw [he]
  exact MeasurableSet.iUnion fun b => hf b.1

private lemma factor_comap_le {X B C : Type*} (f : X → B) (g : B → C) :
    MeasurableSpace.comap (g ∘ f) ⊤ ≤ MeasurableSpace.comap f ⊤ := by
  intro s hs
  obtain ⟨t, _, rfl⟩ := hs
  exact ⟨g ⁻¹' t, trivial, rfl⟩

private lemma measurable_perm_pow {X : Type*} [MeasurableSpace X]
    (e : Equiv.Perm X) (he : Measurable e) (n : ℕ) :
    Measurable (e ^ n : Equiv.Perm X) := by
  induction n with
  | zero =>
      rw [pow_zero]
      exact measurable_id
  | succ n ih =>
      rw [pow_succ']
      exact he.comp ih

private lemma measurable_equiv_zpow {X : Type*} [MeasurableSpace X]
    (e : X ≃ᵐ X) (n : ℤ) :
    Measurable ((e : Equiv.Perm X) ^ n : Equiv.Perm X) := by
  cases n with
  | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast]
      exact measurable_perm_pow _ e.measurable n
  | negSucc n =>
      change Measurable ((e : Equiv.Perm X) ^ (-((n + 1 : ℕ) : ℤ)) : Equiv.Perm X)
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      exact measurable_perm_pow _ e.symm.measurable (n + 1)

private lemma measurable_actZ {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (g : Lat k) :
    Measurable (actZ S g) := by
  let f := fun (y : X) (j : Fin k) => ((S j : Equiv.Perm X) ^ (g j)) y
  have h : ∀ l : List (Fin k), Measurable (fun x => l.foldl f x) := by
    intro l
    induction l with
    | nil => exact measurable_id
    | cons j l ih =>
        exact ih.comp (measurable_equiv_zpow (S j) (g j))
  exact h (List.finRange k)

private lemma measurable_joinObs {X : Type*} [MeasurableSpace X] {k N : ℕ}
    (S : Fin k → X ≃ᵐ X) (F : Finset (Lat k)) (β : X → Fin N)
    (hβ : ∀ a, MeasurableSet (β ⁻¹' {a})) :
    Measurable (joinObs S F β) := by
  apply measurable_pi_lambda
  intro i
  exact (fibers_measurable β hβ).comp (measurable_actZ S i.1)

private lemma joinObs_fibers {X : Type*} [MeasurableSpace X] {k N : ℕ}
    (S : Fin k → X ≃ᵐ X) (F : Finset (Lat k)) (β : X → Fin N)
    (hβ : ∀ a, MeasurableSet (β ⁻¹' {a})) :
    ∀ a, MeasurableSet (joinObs S F β ⁻¹' {a}) :=
  fun a => (measurable_joinObs S F β hβ) (measurableSet_singleton a)

private lemma entropy_pair_fibers {X B C : Type*} [MeasurableSpace X]
    (f : X → B) (g : X → C)
    (hf : ∀ b, MeasurableSet (f ⁻¹' {b}))
    (hg : ∀ c, MeasurableSet (g ⁻¹' {c})) :
    ∀ p, MeasurableSet ((fun x => (f x, g x)) ⁻¹' {p}) := by
  rintro ⟨b, c⟩
  have he : (fun x => (f x, g x)) ⁻¹' {(b, c)} =
      f ⁻¹' {b} ∩ g ⁻¹' {c} := by
    ext x
    simp
  rw [he]
  exact (hf b).inter (hg c)

private lemma entropy_pi_bound {X I : Type*} {m : MeasurableSpace X}
    [m₀ : MeasurableSpace X] [Fintype I] [DecidableEq I]
    {N : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    (hm : m ≤ m₀)
    (Y : X → I → Fin N) (hY : Measurable Y)
    (a : Fin N) (δ : ℝ)
    (hδ : ∀ i : I, condEntropySubalg μ m (fun x => Y x i) ≤ δ) :
    condEntropySubalg μ m Y ≤ (Fintype.card I : ℝ) * δ := by
  classical
  let Z : Finset I → X → I → Fin N :=
    fun s x i => if i ∈ s then Y x i else a
  have hZ : ∀ s, Measurable (Z s) := by
    intro s
    apply measurable_pi_lambda
    intro i
    by_cases hi : i ∈ s
    · simp only [Z, if_pos hi]
      exact (measurable_pi_apply i).comp hY
    · simp only [Z, if_neg hi]
      exact measurable_const
  have hZf : ∀ s b, MeasurableSet (Z s ⁻¹' {b}) :=
    fun s b => hZ s (measurableSet_singleton b)
  have hYi : ∀ i b, MeasurableSet ((fun x => Y x i) ⁻¹' {b}) :=
    fun i b => ((measurable_pi_apply i).comp hY) (measurableSet_singleton b)
  have h : ∀ s : Finset I, condEntropySubalg μ m (Z s) ≤ (s.card : ℝ) * δ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        have he : Z ∅ = (fun _ : X => fun _ : I => a) := by
          funext x i
          simp [Z]
        have hu : ∀ u : Unit, MeasurableSet ((fun _ : X => ()) ⁻¹' {u}) := by
          intro u
          cases u
          simp
        calc
          condEntropySubalg μ m (Z ∅) ≤ shannonEntropy μ (Z ∅) :=
            condEntropySubalg_le_shannonEntropy μ hm _ (hZf ∅)
          _ ≤ shannonEntropy μ (fun _ : X => ()) := by
            rw [he]
            exact shannonEntropy_comp_le μ (fun _ : X => ()) hu
              (fun _ : Unit => fun _ : I => a)
          _ = ((∅ : Finset I).card : ℝ) * δ := by
            simp [shannonEntropy, Real.negMulLog]
    | @insert i s hi ih =>
        let P : X → Fin N × (I → Fin N) := fun x => (Y x i, Z s x)
        let g : Fin N × (I → Fin N) → I → Fin N :=
          fun p j => if j = i then p.1 else p.2 j
        have he : Z (insert i s) = g ∘ P := by
          funext x j
          by_cases hj : j = i
          · subst j
            simp [Z, g, P]
          · simp [Z, g, P, hj]
        have hp : ∀ p, MeasurableSet (P ⁻¹' {p}) :=
          entropy_pair_fibers _ _ (hYi i) (hZf s)
        calc
          condEntropySubalg μ m (Z (insert i s)) ≤ condEntropySubalg μ m P := by
            rw [he]
            exact condEntropySubalg_comp_le μ hm P hp g
          _ ≤ condEntropySubalg μ m (fun x => Y x i) + condEntropySubalg μ m (Z s) :=
            condEntropySubalg_pair_le_add μ hm _ _ (hYi i) (hZf s)
          _ ≤ δ + (s.card : ℝ) * δ := add_le_add (hδ i) ih
          _ = ((insert i s).card : ℝ) * δ := by
            rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
            ring
  have he : Z Finset.univ = Y := by
    funext x i
    simp [Z]
  simpa only [he, Finset.card_univ] using h Finset.univ

private lemma entropy_predict_bound {X : Type*} {m : MeasurableSpace X}
    [m₀ : MeasurableSpace X]
    {d k M N : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    (S : Fin k → X ≃ᵐ X) (T : Fin d → X ≃ᵐ X)
    (hm : m ≤ m₀)
    (α : X → Fin M) (hα : ∀ a, MeasurableSet (α ⁻¹' {a}))
    (β : X → Fin N) (hβ : ∀ b, MeasurableSet (β ⁻¹' {b}))
    (q : Lat k → Lat d) (δ : ℝ)
    (hp : ∀ s, condEntropySubalg μ
      (MeasurableSpace.comap (fun x => β (actZ S s x)) ⊤ ⊔ m)
      (fun x => α (actZ T (q s) x)) < δ)
    (F : Finset (Lat k)) :
    condEntropySubalg μ m (joinObs T (F.image q) α) ≤
      shannonEntropy μ (joinObs S F β) + ((F.image q).card : ℝ) * δ := by
  classical
  let E := F.image q
  let Y := joinObs T E α
  let Z := joinObs S F β
  let m' := MeasurableSpace.comap Z ⊤ ⊔ m
  letI : MeasurableSpace X := m₀
  have hY : ∀ a, MeasurableSet (Y ⁻¹' {a}) := joinObs_fibers T E α hα
  have hZ : ∀ b, MeasurableSet (Z ⁻¹' {b}) := joinObs_fibers S F β hβ
  have hm' : m' ≤ m₀ := sup_le (fibers_comap_le Z hZ) hm
  have hsite : ∀ i : E, condEntropySubalg μ m' (fun x => Y x i) ≤ δ := by
    intro i
    obtain ⟨s, hs, he⟩ := Finset.mem_image.mp i.2
    let b : X → Fin N := fun x => β (actZ S s x)
    have hb : MeasurableSpace.comap b ⊤ ≤ MeasurableSpace.comap Z ⊤ :=
      factor_comap_le Z (fun z => z ⟨s, hs⟩)
    have hle : MeasurableSpace.comap b ⊤ ⊔ m ≤ m' :=
      sup_le_sup hb le_rfl
    have hy : (fun x => Y x i) = (fun x => α (actZ T (q s) x)) := by
      funext x
      change α (actZ T i.1 x) = _
      rw [he]
    rw [hy]
    have hf : ∀ a, MeasurableSet ((fun x => α (actZ T (q s) x)) ⁻¹' {a}) :=
      fun a => measurable_actZ T (q s) (hα a)
    exact (condEntropySubalg_antitone μ hle hm' _ hf).trans (hp s).le
  obtain ⟨x₀⟩ := probability_nonempty μ
  have hpi : condEntropySubalg μ m' Y ≤ (E.card : ℝ) * δ := by
    simpa only [Fintype.card_coe] using
      entropy_pi_bound μ hm' Y (measurable_joinObs T E α hα) (α x₀) δ hsite
  have hpairs := entropy_pair_fibers Y Z hY hZ
  calc
    condEntropySubalg μ m Y ≤ condEntropySubalg μ m (fun x => (Y x, Z x)) :=
      condEntropySubalg_comp_le μ hm (fun x => (Y x, Z x)) hpairs Prod.fst
    _ = condEntropySubalg μ m Z + condEntropySubalg μ m' Y :=
      condEntropySubalg_pair_eq μ hm Y Z hY hZ
    _ ≤ shannonEntropy μ Z + (E.card : ℝ) * δ :=
      add_le_add (condEntropySubalg_le_shannonEntropy μ hm Z hZ) hpi

private lemma cube_card_42 (d L : ℕ) : (latticeCube d L).card = L ^ d := by
  classical
  let f : (Fin d → ℕ) → Lat d := fun x i => (x i : ℤ)
  have hf : Function.Injective f := by
    intro x y h
    funext i
    have hi : (x i : ℤ) = (y i : ℤ) := congrFun h i
    exact_mod_cast hi
  unfold latticeCube
  rw [Finset.card_image_of_injective _ hf, Fintype.card_piFinset]
  simp

private lemma entropy_fin_function_bound {X I : Type*} [MeasurableSpace X]
    [Fintype I] [DecidableEq I] {N : ℕ} [Nonempty (Fin N)]
    (μ : Measure X) [IsProbabilityMeasure μ] (Y : X → I → Fin N)
    (hY : ∀ a, MeasurableSet (Y ⁻¹' {a})) :
    shannonEntropy μ Y ≤ (Fintype.card I : ℝ) * Real.log (N : ℝ) := by
  classical
  have h := shannonEntropy_le_log_card μ Y hY
  simpa [Fintype.card_fun, Real.log_pow] using h

private lemma cube_entropy_bounded {X : Type*} {m : MeasurableSpace X}
    [m₀ : MeasurableSpace X]
    {d M : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    (T : Fin d → X ≃ᵐ X) (hm : m ≤ m₀)
    (α : X → Fin M) (hα : ∀ a, MeasurableSet (α ⁻¹' {a})) :
    IsBoundedUnder (· ≤ ·) atTop (fun L : ℕ =>
      ((L : ℝ) ^ d)⁻¹ * condEntropySubalg μ m (joinObs T (latticeCube d L) α)) := by
  classical
  obtain ⟨x₀⟩ := probability_nonempty μ
  letI : Nonempty (Fin M) := ⟨α x₀⟩
  refine ⟨Real.log (M : ℝ), ?_⟩
  change ∀ᶠ L : ℕ in atTop,
    ((L : ℝ) ^ d)⁻¹ * condEntropySubalg μ m (joinObs T (latticeCube d L) α) ≤ _
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
  have hpos : 0 < (L : ℝ) ^ d :=
    pow_pos (by exact_mod_cast (show 0 < L by omega)) _
  have hf := joinObs_fibers T (latticeCube d L) α hα
  have h := (condEntropySubalg_le_shannonEntropy μ hm _ hf).trans
    (entropy_fin_function_bound μ _ hf)
  rw [Fintype.card_coe, cube_card_42, Nat.cast_pow] at h
  rw [inv_mul_eq_div]
  exact (div_le_iff₀ hpos).2 (by simpa [mul_comm] using h)

private lemma scaled_digit_nonempty {k a b : ℕ} (p : ℕ) :
    (digitSumSet (scaledVertexDigits k a b) p).Nonempty := by
  classical
  let u : Fin p → Lat k :=
    fun j => ((a * b ^ j.1 : ℕ) : ℤ) • vertexVec (0 : Fin (k + 1))
  have hu : u ∈ Fintype.piFinset (fun j : Fin p => scaledVertexDigits k a b j.1) := by
    apply Fintype.mem_piFinset.mpr
    intro j
    exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  exact ⟨_, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩

/-- Theorem 4.2 (`sim:thm:simplexrank`), forward direction (proved from Lean's three standard
axioms alone):
if `0, A e_1, ..., A e_k` are pairwise distinct (`SeparatesVertices A`), then (4.1) and (4.2)
imply `L^{-d} H(⋁_{v ∈ Q_L^d} T^v α | m) → 0`. -/
theorem theorem_4_2_forward {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {X : Type} [m₀ : MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (S : Fin k → X ≃ᵐ X) (hSmp : ∀ j, MeasurePreserving (S j) μ μ)
    (hScomm : ∀ i j x, S i (S j x) = S j (S i x))
    (T : Fin d → X ≃ᵐ X) (hTmp : ∀ i, MeasurePreserving (T i) μ μ)
    (hTcomm : ∀ i j x, T i (T j x) = T j (T i x))
    (m : MeasurableSpace X) (hm : m ≤ m₀)
    (hmT : ∀ i : Fin d, MeasurableSpace.comap (T i) m = m)
    (A : Matrix (Fin d) (Fin k) ℝ) (hsep : SeparatesVertices A)
    {M : ℕ} (α : X → Fin M) (hα : ∀ a : Fin M, MeasurableSet[m₀] (α ⁻¹' {a}))
    (h41 : @SparsePartitionZeroEntropy X m₀ k μ S)
    (h42 : @UniformSitePrediction X m₀ d k μ S T m A M α) :
    Tendsto (fun L : ℕ =>
      ((L : ℝ) ^ d)⁻¹ * condEntropySubalg μ m (@joinObs X (Fin M) m₀ d T (latticeCube d L) α))
      atTop (𝓝 0) := by
  classical
  letI : MeasurableSpace X := m₀
  let sys : CommSystem d := ⟨X, m₀, μ, inferInstance, T, hTmp, hTcomm⟩
  let f : ℕ → ℝ := fun L =>
    ((L : ℝ) ^ d)⁻¹ * condEntropySubalg μ m (joinObs T (latticeCube d L) α)
  have hf : ∀ L, 0 ≤ f L := by
    intro L
    exact mul_nonneg (by positivity)
      (condEntropySubalg_nonneg μ hm _ (joinObs_fibers T (latticeCube d L) α hα))
  have hb : IsBoundedUnder (· ≤ ·) atTop f := cube_entropy_bounded μ T hm α hα
  obtain ⟨a, b, _, _, hD, hinj⟩ := exists_injective_floorProj_digits hd hk A hsep
  let D := scaledVertexDigits k a b
  change Tendsto f atTop (𝓝 0)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro r hr
    exact Eventually.of_forall fun L => hr.trans_le (hf L)
  · intro ε hε
    obtain ⟨N, β, hβ, hp⟩ := h42 (ε / 2) (half_pos hε)
    have ht := h41 N β hβ D hD
    obtain ⟨p, hp'⟩ := (ht.eventually (gt_mem_nhds (half_pos hε))).exists
    let F := digitSumSet D p
    let E := F.image (floorProj A)
    have hF : F.Nonempty := scaled_digit_nonempty p
    have hE : E.Nonempty := hF.image _
    have hc : E.card = F.card := Finset.card_image_iff.mpr (hinj p)
    have hcpos : 0 < (F.card : ℝ) := by exact_mod_cast hF.card_pos
    have hsmall : shannonEntropy μ (joinObs S F β) / (F.card : ℝ) < ε / 2 := hp'
    have hpred : condEntropySubalg μ m (joinObs T E α) ≤
        shannonEntropy μ (joinObs S F β) + (E.card : ℝ) * (ε / 2) :=
      entropy_predict_bound μ S T hm α hα β hβ (floorProj A) (ε / 2) hp F
    have hlim : limsup f atTop ≤
        condEntropySubalg μ m (joinObs T E α) / (E.card : ℝ) :=
      limsup_cube_condEntropy_le hd sys hm hmT α hα E hE
    have hlt : limsup f atTop < ε := by
      apply hlim.trans_lt
      rw [hc] at hpred ⊢
      apply (div_lt_iff₀ hcpos).2
      have hs := (div_lt_iff₀ hcpos).1 hsmall
      linarith
    let U : Set ℝ := {r | ∀ᶠ L in atTop, f L ≤ r}
    have hU : U.Nonempty := hb
    change sInf U < ε at hlt
    by_contra h
    apply (not_le.mpr hlt)
    refine le_csInf hU ?_
    intro r hr
    by_contra! hr'
    have hev : ∀ᶠ L in atTop, f L ≤ r := hr
    exact h (hev.mono fun L hL => hL.trans_lt hr')

private def linearValue {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ)
    (s : Lat k) : Fin d → ℝ :=
  fun i => ∑ j : Fin k, A i j * (s j : ℝ)

private lemma entropy_image_bound {X : Type*} [MeasurableSpace X]
    {k N : ℕ} {V : Type*} (μ : Measure X) [IsProbabilityMeasure μ]
    (S : Fin k → X ≃ᵐ X) (β : X → Fin N)
    (hβ : ∀ a, MeasurableSet (β ⁻¹' {a}))
    (q : Lat k → V) [DecidableEq V]
    (hq : ∀ s t, q s = q t → actZ S s = actZ S t)
    (F : Finset (Lat k)) :
    shannonEntropy μ (joinObs S F β) ≤
      ((F.image q).card : ℝ) * Real.log (N : ℝ) := by
  classical
  obtain ⟨x₀⟩ := probability_nonempty μ
  letI : Nonempty (Fin N) := ⟨β x₀⟩
  let E := F.image q
  have hex : ∀ e : E, ∃ s : Lat k, s ∈ F ∧ q s = e.1 := by
    intro e
    exact Finset.mem_image.mp e.2
  let r : E → Lat k := fun e => Classical.choose (hex e)
  have hr : ∀ e : E, q (r e) = e.1 :=
    fun e => (Classical.choose_spec (hex e)).2
  let Y : X → E → Fin N := fun x e => β (actZ S (r e) x)
  have hY : Measurable Y := by
    apply measurable_pi_lambda
    intro e
    exact (fibers_measurable β hβ).comp (measurable_actZ S (r e))
  have hYf : ∀ a, MeasurableSet (Y ⁻¹' {a}) :=
    fun a => hY (measurableSet_singleton a)
  let j : F → E := fun s => ⟨q s.1, Finset.mem_image_of_mem q s.2⟩
  let g : (E → Fin N) → F → Fin N := fun y s => y (j s)
  have he : joinObs S F β = g ∘ Y := by
    funext x s
    change β (actZ S s.1 x) = β (actZ S (r (j s)) x)
    rw [hq s.1 (r (j s)) (hr (j s)).symm]
  rw [he]
  apply (shannonEntropy_comp_le μ Y hYf g).trans
  simpa only [Fintype.card_coe] using entropy_fin_function_bound μ Y hYf

private lemma sparse_of_linear_factor {X : Type*} [MeasurableSpace X]
    {d k : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    (S : Fin k → X ≃ᵐ X) (A : Matrix (Fin d) (Fin k) ℝ)
    (hnotsep : ¬ SeparatesVertices A)
    (hS : ∀ s t, linearValue A s = linearValue A t → actZ S s = actZ S t) :
    SparsePartitionZeroEntropy μ S := by
  classical
  intro N β hβ D hD
  obtain ⟨⟨B, hB⟩, hdiff, huniq, _⟩ := hD
  obtain ⟨x₀⟩ := probability_nonempty μ
  have hN : 1 ≤ N := by
    have := (β x₀).isLt
    omega
  have hlog : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hN)
  let r := (B : ℝ) / ((B : ℝ) + 1)
  have hr0 : 0 ≤ r := by unfold r; positivity
  have hr1 : r < 1 := by
    unfold r
    rw [div_lt_iff₀ (by positivity : 0 < (B : ℝ) + 1)]
    linarith
  have ht : Tendsto (fun p : ℕ => r ^ p * Real.log (N : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const
      (Real.log (N : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ ?_
  · intro p
    exact div_nonneg (shannonEntropy_nonneg μ _) (by positivity)
  · intro p
    let F := digitSumSet D p
    let E := F.image (linearValue A)
    have hent : shannonEntropy μ (joinObs S F β) ≤
        (E.card : ℝ) * Real.log (N : ℝ) :=
      entropy_image_bound μ S β hβ (linearValue A) hS F
    have hcoll : E.card * (B + 1) ^ p ≤ B ^ p * F.card := by
      have h := collision_image_card_bound (M := B + 1) (by omega) A hnotsep D
        (fun j => (hB j).trans (by omega)) hdiff huniq p
      change E.card * (B + 1) ^ p ≤ (B + 1 - 1) ^ p * F.card at h
      simpa only [Nat.add_sub_cancel] using h
    have hcast : (E.card : ℝ) * ((B : ℝ) + 1) ^ p ≤
        (B : ℝ) ^ p * (F.card : ℝ) := by
      exact_mod_cast hcoll
    change shannonEntropy μ (joinObs S F β) / (F.card : ℝ) ≤ _
    by_cases hz : F.card = 0
    · rw [hz, Nat.cast_zero, div_zero]
      exact mul_nonneg (pow_nonneg hr0 _) hlog
    have hpos : 0 < (F.card : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hz
    have hratio : (E.card : ℝ) / (F.card : ℝ) ≤ r ^ p := by
      unfold r
      rw [div_pow]
      exact (div_le_div_iff₀ hpos (by positivity)).2 hcast
    calc
      shannonEntropy μ (joinObs S F β) / (F.card : ℝ) ≤
          ((E.card : ℝ) * Real.log (N : ℝ)) / (F.card : ℝ) :=
        div_le_div_of_nonneg_right hent hpos.le
      _ = ((E.card : ℝ) / (F.card : ℝ)) * Real.log (N : ℝ) := by ring
      _ ≤ r ^ p * Real.log (N : ℝ) := mul_le_mul_of_nonneg_right hratio hlog

private abbrev PhaseCoordinate := ↥(Set.Ico (0 : ℝ) 1)
private abbrev Phase (d : ℕ) := Fin d → PhaseCoordinate
private abbrev FairField (d : ℕ) := Lat d → Fin 2
private abbrev Suspension (d : ℕ) := Phase d × FairField d

private def wrap (x : ℝ) : PhaseCoordinate :=
  ⟨Int.fract x, Int.fract_nonneg x, Int.fract_lt_one x⟩

private def rotate (v : ℝ) (u : PhaseCoordinate) : PhaseCoordinate :=
  wrap (u.1 + v)

private def rotateVec {d : ℕ} (v : Fin d → ℝ) (u : Phase d) : Phase d :=
  fun i => rotate (v i) (u i)

private def carryVec {d : ℕ} (v : Fin d → ℝ) (u : Phase d) : Lat d :=
  fun i => ⌊(u i).1 + v i⌋

private def fieldShift {d : ℕ} (g : Lat d) (w : FairField d) : FairField d :=
  fun i => w (i + g)

private def move {d : ℕ} (v : Fin d → ℝ) (x : Suspension d) : Suspension d :=
  (rotateVec v x.1, fieldShift (carryVec v x.1) x.2)

private lemma floor_phase (u : PhaseCoordinate) : ⌊u.1⌋ = 0 := by
  apply Int.floor_eq_iff.mpr
  simpa only [Int.cast_zero, zero_add] using
    (show 0 ≤ u.1 ∧ u.1 < 1 from u.2)

private lemma wrap_phase (u : PhaseCoordinate) : wrap u.1 = u := by
  apply Subtype.ext
  change Int.fract u.1 = u.1
  simp [Int.fract, floor_phase u]

private lemma wrap_sub_int (x : ℝ) (n : ℤ) :
    wrap (x - (n : ℝ)) = wrap x := by
  apply Subtype.ext
  change Int.fract (x - (n : ℝ)) = Int.fract x
  simp only [Int.fract, Int.floor_sub_intCast, Int.cast_sub]
  ring

private lemma rotate_add (v w : ℝ) (u : PhaseCoordinate) :
    rotate v (rotate w u) = rotate (v + w) u := by
  change wrap (Int.fract (u.1 + w) + v) = wrap (u.1 + (v + w))
  have he : Int.fract (u.1 + w) + v =
      u.1 + (v + w) - (⌊u.1 + w⌋ : ℝ) := by
    unfold Int.fract
    ring
  rw [he, wrap_sub_int]

private lemma carry_add {d : ℕ} (v w : Fin d → ℝ) (u : Phase d) :
    carryVec v (rotateVec w u) + carryVec w u = carryVec (v + w) u := by
  funext i
  change ⌊Int.fract ((u i).1 + w i) + v i⌋ + ⌊(u i).1 + w i⌋ =
    ⌊(u i).1 + (v i + w i)⌋
  have he : Int.fract ((u i).1 + w i) + v i =
      (u i).1 + (v i + w i) - (⌊(u i).1 + w i⌋ : ℝ) := by
    unfold Int.fract
    ring
  rw [he, Int.floor_sub_intCast]
  omega

private lemma move_zero {d : ℕ} (x : Suspension d) : move 0 x = x := by
  have hr : rotateVec 0 x.1 = x.1 := by
    funext i
    simpa [rotateVec, rotate] using wrap_phase (x.1 i)
  have hc : carryVec 0 x.1 = 0 := by
    funext i
    simp [carryVec, floor_phase]
  have hf : fieldShift (0 : Lat d) x.2 = x.2 := by
    funext i
    change x.2 (i + 0) = x.2 i
    rw [add_zero]
  change (rotateVec 0 x.1, fieldShift (carryVec 0 x.1) x.2) = x
  rw [hr, hc, hf]

private lemma move_add {d : ℕ} (v w : Fin d → ℝ) (x : Suspension d) :
    move v (move w x) = move (v + w) x := by
  apply Prod.ext
  · funext i
    exact rotate_add (v i) (w i) (x.1 i)
  · funext i
    change x.2 ((i + carryVec v (rotateVec w x.1)) + carryVec w x.1) =
      x.2 (i + carryVec (v + w) x.1)
    rw [add_assoc, carry_add]

private lemma move_comm {d : ℕ} (v w : Fin d → ℝ) (x : Suspension d) :
    move v (move w x) = move w (move v x) := by
  rw [move_add, move_add, add_comm v w]

private lemma measurable_wrap : Measurable wrap := by
  have hf : Measurable (fun x : ℝ => ⌊x⌋) := Int.floor_mono.measurable
  have h : Measurable (fun x : ℝ => Int.fract x) := by
    unfold Int.fract
    have hc : Measurable (fun n : ℤ => (n : ℝ)) := measurable_of_countable _
    exact measurable_id.sub (hc.comp hf)
  exact h.subtype_mk

private lemma measurable_rotate (v : ℝ) : Measurable (rotate v) :=
  measurable_wrap.comp (measurable_subtype_coe.add_const v)

private lemma measurable_rotateVec {d : ℕ} (v : Fin d → ℝ) :
    Measurable (rotateVec v) := by
  apply measurable_pi_lambda
  intro i
  exact (measurable_rotate (v i)).comp (measurable_pi_apply i)

private lemma measurable_carryVec {d : ℕ} (v : Fin d → ℝ) :
    Measurable (carryVec v) := by
  have hf : Measurable (fun x : ℝ => ⌊x⌋) := Int.floor_mono.measurable
  apply measurable_pi_lambda
  intro i
  exact hf.comp ((measurable_subtype_coe.comp (measurable_pi_apply i)).add_const (v i))

private lemma measurable_select {X I B : Type*} [MeasurableSpace X]
    [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    [MeasurableSpace B] {f : X → I} (hf : Measurable f)
    (g : I → X → B) (hg : ∀ i, Measurable (g i)) :
    Measurable (fun x => g (f x) x) := by
  intro s hs
  have he : (fun x => g (f x) x) ⁻¹' s =
      ⋃ i : I, (f ⁻¹' {i}) ∩ (g i ⁻¹' s) := by
    ext x
    simp
  rw [he]
  exact MeasurableSet.iUnion fun i =>
    (hf (measurableSet_singleton i)).inter (hg i hs)

private lemma measurable_move {d : ℕ} (v : Fin d → ℝ) : Measurable (move v) := by
  have h : Measurable (fun x : Suspension d =>
      fieldShift (carryVec v x.1) x.2) := by
    apply measurable_pi_lambda
    intro i
    exact measurable_select ((measurable_carryVec v).comp measurable_fst)
      (fun g (x : Suspension d) => x.2 (i + g))
      (fun g => (measurable_pi_apply (i + g)).comp measurable_snd)
  exact ((measurable_rotateVec v).comp measurable_fst).prodMk h

private def moveEquiv {d : ℕ} (v : Fin d → ℝ) : Suspension d ≃ᵐ Suspension d where
  toFun := move v
  invFun := move (-v)
  left_inv := by
    intro x
    rw [move_add, neg_add_cancel, move_zero]
  right_inv := by
    intro x
    rw [move_add, add_neg_cancel, move_zero]
  measurable_toFun := measurable_move v
  measurable_invFun := measurable_move (-v)

private lemma moveEquiv_pow {d : ℕ} (v : Fin d → ℝ)
    (n : ℕ) (x : Suspension d) :
    ((moveEquiv v : Equiv.Perm (Suspension d)) ^ n) x =
      move ((n : ℝ) • v) x := by
  induction n with
  | zero =>
      rw [pow_zero, Nat.cast_zero, zero_smul, move_zero]
      rfl
  | succ n ih =>
      rw [pow_succ']
      change move v (((moveEquiv v : Equiv.Perm (Suspension d)) ^ n) x) = _
      rw [ih, move_add, Nat.cast_succ, add_smul, one_smul, add_comm v]

private lemma moveEquiv_zpow {d : ℕ} (v : Fin d → ℝ)
    (n : ℤ) (x : Suspension d) :
    ((moveEquiv v : Equiv.Perm (Suspension d)) ^ n) x =
      move ((n : ℝ) • v) x := by
  cases n with
  | ofNat n =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast]
      exact moveEquiv_pow v n x
  | negSucc n =>
      change ((moveEquiv v : Equiv.Perm (Suspension d)) ^ (-((n + 1 : ℕ) : ℤ))) x =
        move (((-((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) • v) x
      rw [zpow_neg, zpow_natCast, ← inv_pow, Int.cast_neg, Int.cast_natCast,
        neg_smul, ← smul_neg]
      exact moveEquiv_pow (-v) (n + 1) x

private lemma finRange_map_sum {V : Type*} [AddCommMonoid V]
    (k : ℕ) (f : Fin k → V) :
    ((List.finRange k).map f).sum = ∑ i : Fin k, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [List.finRange_succ, List.map_cons, List.map_map, List.sum_cons,
        ih, Fin.sum_univ_succ]
      rfl

private lemma actZ_move {d k : ℕ} (v : Fin k → Fin d → ℝ)
    (s : Lat k) (x : Suspension d) :
    actZ (fun j => moveEquiv (v j)) s x =
      move (∑ j : Fin k, (s j : ℝ) • v j) x := by
  let f : Fin k → Fin d → ℝ := fun j => (s j : ℝ) • v j
  let step : Suspension d → Fin k → Suspension d :=
    fun y j => ((moveEquiv (v j) : Equiv.Perm (Suspension d)) ^ (s j)) y
  have h : ∀ (l : List (Fin k)) (y : Suspension d),
      l.foldl step y = move (l.map f).sum y := by
    intro l
    induction l with
    | nil =>
        intro y
        simp [move_zero]
    | cons j l ih =>
        intro y
        rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
        change move (l.map f).sum
          (((moveEquiv (v j) : Equiv.Perm (Suspension d)) ^ (s j)) y) = _
        rw [moveEquiv_zpow, move_add]
        congr 1
        exact add_comm _ _
  change (List.finRange k).foldl step x = _
  rw [h, finRange_map_sum]

private def columnAction {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ)
    (j : Fin k) : Suspension d ≃ᵐ Suspension d :=
  moveEquiv (fun i => A i j)

private def axisAction {d : ℕ} (j : Fin d) : Suspension d ≃ᵐ Suspension d :=
  moveEquiv (fun i => if i = j then 1 else 0)

private def originBit {d : ℕ} (x : Suspension d) : Fin 2 := x.2 0

private lemma columnAction_actZ {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ)
    (s : Lat k) (x : Suspension d) :
    actZ (columnAction A) s x = move (linearValue A s) x := by
  unfold columnAction
  rw [actZ_move]
  have he : (∑ j : Fin k, (s j : ℝ) • (fun i => A i j)) = linearValue A s := by
    funext i
    simp [linearValue, Finset.sum_apply, mul_comm]
  rw [he]

private lemma axisAction_actZ {d : ℕ} (g : Lat d) (x : Suspension d) :
    actZ axisAction g x = move (fun i => (g i : ℝ)) x := by
  unfold axisAction
  rw [actZ_move]
  have he : (∑ j : Fin d, (g j : ℝ) •
      (fun i : Fin d => if i = j then (1 : ℝ) else 0)) =
      (fun i => (g i : ℝ)) := by
    funext i
    simp [Finset.sum_apply, mul_ite]
  rw [he]

private lemma originBit_axis {d : ℕ} (g : Lat d) (x : Suspension d) :
    originBit (actZ axisAction g x) = x.2 g := by
  rw [axisAction_actZ]
  have hc : carryVec (fun i => (g i : ℝ)) x.1 = g := by
    funext i
    simp [carryVec, Int.floor_add_intCast, floor_phase]
  change x.2 (0 + carryVec (fun i => (g i : ℝ)) x.1) = x.2 g
  rw [hc, zero_add]

private lemma originBit_measurable {d : ℕ} : Measurable (@originBit d) :=
  (measurable_pi_apply 0).comp measurable_snd

private lemma independent_product {I B : Type} [Countable I] [MeasurableSpace B]
    [MeasurableSingletonClass B] (ν : Measure B) [IsProbabilityMeasure ν] :
    ∃ μ : Measure (I → B), IsProbabilityMeasure μ ∧
      (∀ (F : Finset I) (t : I → Set B), (∀ i, MeasurableSet (t i)) →
        μ (Set.pi (F : Set I) t) = ∏ i ∈ F, ν (t i)) ∧
      ∀ (e : Equiv.Perm I) (f : I → B → B),
        (∀ i, MeasurePreserving (f i) ν ν) →
        MeasurePreserving (fun x i => f i (x (e i))) μ μ := by
  classical
  let μ : Measure (I → B) := Measure.infinitePi (fun _ : I => ν)
  have hμ : IsProbabilityMeasure μ := by
    unfold μ
    infer_instance
  letI : IsProbabilityMeasure μ := hμ
  have hrect : ∀ (F : Finset I) (t : I → Set B), (∀ i, MeasurableSet (t i)) →
      μ (Set.pi (F : Set I) t) = ∏ i ∈ F, ν (t i) := by
    intro F t ht
    unfold μ
    apply Measure.infinitePi_pi <;> intros <;> exact ht _
  have hmeas : ∀ (F : Finset I) (t : I → Set B), (∀ i, MeasurableSet (t i)) →
      MeasurableSet (Set.pi (F : Set I) t) := by
    intro F t ht
    have he : Set.pi (F : Set I) t =
        ⋂ i : F, (fun x : I → B => x i.1) ⁻¹' t i.1 := by
      ext x
      constructor
      · intro hx
        exact Set.mem_iInter.mpr fun i => hx i.1 i.2
      · intro hx i hi
        exact Set.mem_iInter.mp hx ⟨i, hi⟩
    rw [he]
    exact MeasurableSet.iInter fun i => measurable_pi_apply i.1 (ht i.1)
  refine ⟨μ, hμ, hrect, ?_⟩
  intro e f hf
  let g : (I → B) → I → B := fun x i => f i (x (e i))
  have hg : Measurable g := by
    apply measurable_pi_lambda
    intro i
    exact (hf i).measurable.comp (measurable_pi_apply (e i))
  have hpre : ∀ (F : Finset I) (t : I → Set B), (∀ i, MeasurableSet (t i)) →
      μ (g ⁻¹' Set.pi (F : Set I) t) = μ (Set.pi (F : Set I) t) := by
    intro F t ht
    let u : I → Set B := fun j => f (e.symm j) ⁻¹' t (e.symm j)
    have hu : ∀ j, MeasurableSet (u j) :=
      fun j => (hf (e.symm j)).measurable (ht _)
    have he : g ⁻¹' Set.pi (F : Set I) t =
        Set.pi (↑(F.image e) : Set I) u := by
      ext x
      constructor
      · intro hx j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        change f (e.symm (e i)) (x (e i)) ∈ t (e.symm (e i))
        rw [e.symm_apply_apply]
        exact hx i hi
      · intro hx i hi
        have h := hx (e i) (Finset.mem_image_of_mem e hi)
        change f (e.symm (e i)) (x (e i)) ∈ t (e.symm (e i)) at h
        rw [e.symm_apply_apply] at h
        exact h
    rw [he, hrect _ _ hu, hrect _ _ ht, Finset.prod_image e.injective.injOn]
    apply Finset.prod_congr rfl
    intro i _
    change ν (f (e.symm (e i)) ⁻¹' t (e.symm (e i))) = ν (t i)
    rw [e.symm_apply_apply]
    exact (hf i).measure_preimage (ht i).nullMeasurableSet
  let C : Set (Set (I → B)) := {s | ∃ (F : Finset I) (t : I → Set B),
    (∀ i, MeasurableSet (t i)) ∧ s = Set.pi (F : Set I) t}
  have hgen : (inferInstance : MeasurableSpace (I → B)) =
      MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · change (⨆ i : I, MeasurableSpace.comap (fun x : I → B => x i)
        (inferInstance : MeasurableSpace B)) ≤ MeasurableSpace.generateFrom C
      refine iSup_le ?_
      intro i s hs
      obtain ⟨t, ht, rfl⟩ := hs
      apply MeasurableSpace.measurableSet_generateFrom
      refine ⟨{i}, fun _ => t, fun _ => ht, ?_⟩
      ext x
      simp [Set.mem_pi]
    · apply MeasurableSpace.generateFrom_le
      rintro _ ⟨F, t, ht, rfl⟩
      exact hmeas F t ht
  have hpi : IsPiSystem C := by
    rintro _ ⟨F, t, ht, rfl⟩ _ ⟨G, u, hu, rfl⟩ _
    refine ⟨F ∪ G, fun i =>
      (if i ∈ F then t i else Set.univ) ∩
      (if i ∈ G then u i else Set.univ), ?_, ?_⟩
    · intro i
      apply MeasurableSet.inter
      · split
        · exact ht i
        · exact MeasurableSet.univ
      · split
        · exact hu i
        · exact MeasurableSet.univ
    · ext x
      constructor
      · rintro ⟨hx, hy⟩ i _
        constructor
        · split
          · next hi => exact hx i hi
          · exact Set.mem_univ _
        · split
          · next hi => exact hy i hi
          · exact Set.mem_univ _
      · intro hx
        constructor
        · intro i hi
          have h := (hx i (Finset.mem_union_left G hi)).1
          simpa only [if_pos (show i ∈ F from hi)] using h
        · intro i hi
          have h := (hx i (Finset.mem_union_right F hi)).2
          simpa only [if_pos (show i ∈ G from hi)] using h
  refine ⟨hg, ?_⟩
  change μ.map g = μ
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hg hs]
  induction s, hs using MeasurableSpace.induction_on_inter hgen hpi with
  | empty => simp
  | basic s hs =>
      obtain ⟨F, t, ht, rfl⟩ := hs
      exact hpre F t ht
  | compl s hs ih =>
      rw [Set.preimage_compl, measure_compl (hg hs) (measure_ne_top μ _),
        measure_compl hs (measure_ne_top μ _), ih]
  | iUnion s hd hs ih =>
      have hd' : Pairwise (fun i j => Disjoint (g ⁻¹' s i) (g ⁻¹' s j)) := by
        intro i j hij
        exact Set.disjoint_left.mpr fun x hx hy =>
          Set.disjoint_left.mp (hd hij) hx hy
      rw [Set.preimage_iUnion, measure_iUnion hd' (fun i => hg (hs i)),
        measure_iUnion hd hs]
      exact tsum_congr ih

private lemma wrap_segment_shift (s : Set PhaseCoordinate) (hs : MeasurableSet s)
    (a b t : ℝ) :
    volume (((fun x : ℝ => wrap (x + t)) ⁻¹' s) ∩ Set.Ico a b) =
      volume ((wrap ⁻¹' s) ∩ Set.Ico (a + t) (b + t)) := by
  have he : ((fun x : ℝ => wrap (x + t)) ⁻¹' s) ∩ Set.Ico a b =
      (fun x : ℝ => x + t) ⁻¹' ((wrap ⁻¹' s) ∩ Set.Ico (a + t) (b + t)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ico]
    constructor
    · rintro ⟨hx, h₁, h₂⟩
      exact ⟨hx, by linarith, by linarith⟩
    · rintro ⟨hx, h₁, h₂⟩
      exact ⟨hx, by linarith, by linarith⟩
  rw [he]
  have hm : MeasurePreserving (fun x : ℝ => x + t) volume volume := by
    apply measurePreserving_add_right
  exact hm.measure_preimage
    ((measurable_wrap hs).inter measurableSet_Ico).nullMeasurableSet

private lemma wrap_segment_split (s : Set PhaseCoordinate) (hs : MeasurableSet s)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    volume ((wrap ⁻¹' s) ∩ Set.Ico a c) =
      volume ((wrap ⁻¹' s) ∩ Set.Ico a b) +
      volume ((wrap ⁻¹' s) ∩ Set.Ico b c) := by
  have he : (wrap ⁻¹' s) ∩ Set.Ico a c =
      ((wrap ⁻¹' s) ∩ Set.Ico a b) ∪ ((wrap ⁻¹' s) ∩ Set.Ico b c) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Ico]
    constructor
    · rintro ⟨hx, h₁, h₂⟩
      rcases lt_or_ge x b with h | h
      · exact Or.inl ⟨hx, h₁, h⟩
      · exact Or.inr ⟨hx, h, h₂⟩
    · rintro (⟨hx, h₁, h₂⟩ | ⟨hx, h₁, h₂⟩)
      · exact ⟨hx, h₁, h₂.trans_le hbc⟩
      · exact ⟨hx, hab.trans h₁, h₂⟩
  have hd : Disjoint ((wrap ⁻¹' s) ∩ Set.Ico a b)
      ((wrap ⁻¹' s) ∩ Set.Ico b c) := by
    exact Set.disjoint_left.mpr fun _ hx hy => (not_lt.mpr hy.2.1) hx.2.2
  rw [he, measure_union hd ((measurable_wrap hs).inter measurableSet_Ico)]

private lemma rotation_probability :
    ∃ ν : Measure PhaseCoordinate, IsProbabilityMeasure ν ∧
      ∀ v : ℝ, MeasurePreserving (rotate v) ν ν := by
  let ν : Measure PhaseCoordinate :=
    (volume.restrict (Set.Ico (0 : ℝ) 1)).map wrap
  have hν : IsProbabilityMeasure ν := by
    constructor
    unfold ν
    rw [Measure.map_apply measurable_wrap MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico]
    simp
  refine ⟨ν, hν, ?_⟩
  intro v
  refine ⟨measurable_rotate v, ?_⟩
  apply Measure.ext
  intro s hs
  unfold ν
  rw [Measure.map_map (measurable_rotate v) measurable_wrap,
    Measure.map_apply ((measurable_rotate v).comp measurable_wrap) hs,
    Measure.map_apply measurable_wrap hs,
    Measure.restrict_apply (((measurable_rotate v).comp measurable_wrap) hs),
    Measure.restrict_apply (measurable_wrap hs)]
  let t := Int.fract v
  have ht0 : 0 ≤ t := Int.fract_nonneg v
  have ht1 : t ≤ 1 := (Int.fract_lt_one v).le
  have he : rotate v ∘ wrap = fun x : ℝ => wrap (x + t) := by
    funext x
    change wrap (Int.fract x + v) = wrap (x + Int.fract v)
    have h₁ : Int.fract x + v = x + v - (⌊x⌋ : ℝ) := by
      unfold Int.fract
      ring
    have h₂ : x + Int.fract v = x + v - (⌊v⌋ : ℝ) := by
      unfold Int.fract
      ring
    rw [h₁, h₂, wrap_sub_int, wrap_sub_int]
  have hplus : (fun x : ℝ => wrap (x + 1)) = wrap := by
    funext x
    simpa using (wrap_sub_int (x + 1) 1).symm
  have hper := wrap_segment_shift s hs 0 t 1
  rw [hplus, zero_add, add_comm t 1] at hper
  rw [he, wrap_segment_shift s hs 0 1 t, zero_add,
    wrap_segment_split s hs (a := t) (b := 1) (c := 1 + t) ht1 (by linarith),
    wrap_segment_split s hs (a := 0) (b := t) (c := 1) ht0 ht1,
    ← hper, add_comm]

private lemma phase_probability (d : ℕ) :
    ∃ ρ : Measure (Phase d), IsProbabilityMeasure ρ ∧
      ∀ v : Fin d → ℝ, MeasurePreserving (rotateVec v) ρ ρ := by
  obtain ⟨ν, hν, hv⟩ := rotation_probability
  letI : IsProbabilityMeasure ν := hν
  obtain ⟨ρ, hρ, _, hprod⟩ := independent_product (I := Fin d) ν
  refine ⟨ρ, hρ, ?_⟩
  intro v
  exact hprod (Equiv.refl _) (fun i => rotate (v i)) (fun i => hv (v i))

private lemma fair_probability (d : ℕ) :
    ∃ ν : Measure (FairField d), IsProbabilityMeasure ν ∧
      (∀ g : Lat d, MeasurePreserving (fieldShift g) ν ν) ∧
      ∀ (F : Finset (Lat d)) (p : F → Fin 2),
        ν {w | (fun i : F => w i.1) = p} = (2 : ENNReal)⁻¹ ^ F.card := by
  classical
  let c : Measure (Fin 2) :=
    (2 : ENNReal)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)
  have hc : IsProbabilityMeasure c := by
    constructor
    simp only [c, Measure.smul_apply, Measure.add_apply, measure_univ,
      smul_eq_mul, one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)
  letI : IsProbabilityMeasure c := hc
  have hcoin : ∀ b : Fin 2, c {b} = (2 : ENNReal)⁻¹ := by
    intro b
    have hb : b = 0 ∨ b = 1 := by omega
    rcases hb with rfl | rfl <;> simp [c, Measure.smul_apply]
  obtain ⟨ν, hν, hrect, hperm⟩ := independent_product (I := Lat d) c
  refine ⟨ν, hν, ?_, ?_⟩
  · intro g
    exact hperm (Equiv.addRight g) (fun _ => id)
      (fun _ => MeasurePreserving.id c)
  · intro F p
    let t : Lat d → Set (Fin 2) := fun i =>
      if hi : i ∈ F then {p ⟨i, hi⟩} else Set.univ
    have ht : ∀ i, MeasurableSet (t i) := by
      intro i
      by_cases hi : i ∈ F
      · simp [t, hi]
      · simp [t, hi]
    have he : {w : FairField d | (fun i : F => w i.1) = p} =
        Set.pi (F : Set (Lat d)) t := by
      ext w
      constructor
      · intro hw i hi
        have hw' : (fun j : F => w j.1) = p := hw
        change i ∈ F at hi
        have he' : w i = p ⟨i, hi⟩ := congrFun hw' ⟨i, hi⟩
        change w i ∈ t i
        simpa [t, hi] using he'
      · intro hw
        funext i
        have hi := hw i.1 i.2
        simpa [t, i.2] using hi
    rw [he, hrect F t ht]
    calc
      ∏ i ∈ F, c (t i) = ∏ _i ∈ F, (2 : ENNReal)⁻¹ := by
        apply Finset.prod_congr rfl
        intro i hi
        simp [t, hi, hcoin]
      _ = _ := by simp

private lemma move_preserving {d : ℕ}
    (ρ : Measure (Phase d)) [IsProbabilityMeasure ρ]
    (ν : Measure (FairField d)) [IsProbabilityMeasure ν]
    (hρ : ∀ v : Fin d → ℝ, MeasurePreserving (rotateVec v) ρ ρ)
    (hν : ∀ g : Lat d, MeasurePreserving (fieldShift g) ν ν)
    (v : Fin d → ℝ) :
    MeasurePreserving (moveEquiv v) (ρ.prod ν) (ρ.prod ν) := by
  refine ⟨measurable_move v, ?_⟩
  change Measure.map (move v) (ρ.prod ν) = ρ.prod ν
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (measurable_move v) hs,
    Measure.prod_apply ((measurable_move v) hs), Measure.prod_apply hs]
  let f : Phase d → ENNReal := fun u => ν (Prod.mk u ⁻¹' s)
  have hf : Measurable f := measurable_measure_prodMk_left hs
  calc
    (∫⁻ u, ν (Prod.mk u ⁻¹' (move v ⁻¹' s)) ∂ρ) =
        ∫⁻ u, f (rotateVec v u) ∂ρ := by
      apply lintegral_congr
      intro u
      have he : Prod.mk u ⁻¹' (move v ⁻¹' s) =
          fieldShift (carryVec v u) ⁻¹' (Prod.mk (rotateVec v u) ⁻¹' s) := rfl
      rw [he]
      exact (hν (carryVec v u)).measure_preimage
        ((measurable_const.prodMk measurable_id) hs).nullMeasurableSet
    _ = ∫⁻ u, f u ∂ρ := by
      rw [← lintegral_map hf (hρ v).measurable, (hρ v).map_eq]
    _ = _ := rfl

private lemma uniform_finite_entropy {X I : Type*} [MeasurableSpace X] [Fintype I]
    [DecidableEq I]
    (μ : Measure X) (Y : X → I → Fin 2)
    (h : ∀ p, μ (Y ⁻¹' {p}) = (2 : ENNReal)⁻¹ ^ Fintype.card I) :
    shannonEntropy μ Y = (Fintype.card I : ℝ) * Real.log 2 := by
  classical
  let n := Fintype.card I
  have hc : Fintype.card (I → Fin 2) = 2 ^ n := by
    simp [Fintype.card_fun, n]
  have he : ∀ p, (μ (Y ⁻¹' {p})).toReal = ((2 : ℝ)⁻¹) ^ n := by
    intro p
    rw [h p]
    simp [n]
  unfold shannonEntropy
  simp only [he, Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, Real.negMulLog, Real.log_pow, Real.log_inv]
  change (2 : ℝ) ^ n * _ = (n : ℝ) * Real.log 2
  rw [inv_pow]
  field_simp
  <;> ring

private lemma suspension_cube_entropy {d : ℕ}
    (ρ : Measure (Phase d)) [IsProbabilityMeasure ρ]
    (ν : Measure (FairField d)) [IsProbabilityMeasure ν]
    (hfair : ∀ (F : Finset (Lat d)) (p : F → Fin 2),
      ν {w | (fun i : F => w i.1) = p} = (2 : ENNReal)⁻¹ ^ F.card)
    (L : ℕ) (hL : 1 ≤ L) :
    ((L : ℝ) ^ d)⁻¹ *
      condEntropySubalg (ρ.prod ν) ⊥ (joinObs axisAction (latticeCube d L) originBit) =
      Real.log 2 := by
  classical
  let F := latticeCube d L
  let Y : Suspension d → F → Fin 2 := joinObs axisAction F originBit
  have hα : ∀ a, MeasurableSet ((@originBit d) ⁻¹' {a}) :=
    fun a => originBit_measurable (measurableSet_singleton a)
  have hY : ∀ p, MeasurableSet (Y ⁻¹' {p}) :=
    joinObs_fibers axisAction F originBit hα
  have hmass : ∀ p, (ρ.prod ν) (Y ⁻¹' {p}) =
      (2 : ENNReal)⁻¹ ^ Fintype.card F := by
    intro p
    let s : Set (FairField d) := {w | (fun i : F => w i.1) = p}
    have he : Y ⁻¹' {p} = (Set.univ : Set (Phase d)) ×ˢ s := by
      ext x
      have hx : Y x = fun i : F => x.2 i.1 := by
        funext i
        exact originBit_axis i.1 x
      simp [hx, s]
    rw [he, Measure.prod_prod, measure_univ, one_mul, Fintype.card_coe]
    exact hfair F p
  change ((L : ℝ) ^ d)⁻¹ * condEntropySubalg (ρ.prod ν) ⊥ Y = _
  rw [condEntropySubalg_bot _ Y hY, uniform_finite_entropy _ Y hmass,
    Fintype.card_coe]
  have hc : F.card = L ^ d := cube_card_42 d L
  rw [hc, Nat.cast_pow, ← mul_assoc]
  have hpos : 0 < (L : ℝ) ^ d :=
    pow_pos (by exact_mod_cast (show 0 < L by omega)) _
  rw [inv_mul_cancel₀ hpos.ne', one_mul]

private def neighbor {d : ℕ} (t : Fin d → ℝ) (u : Phase d) : Lat d :=
  fun i => if (u i).1 < t i then -1 else 0

private def readNeighbor {d : ℕ} (t : Fin d → ℝ) (x : Suspension d) : Fin 2 :=
  x.2 (neighbor t x.1)

private lemma measurable_neighbor {d : ℕ} (t : Fin d → ℝ) :
    Measurable (neighbor t) := by
  apply measurable_pi_lambda
  intro i
  have h : Measurable (fun u : Phase d => (u i).1) :=
    measurable_subtype_coe.comp (measurable_pi_apply i)
  exact Measurable.ite (measurableSet_lt h measurable_const) measurable_const measurable_const

private lemma measurable_readNeighbor {d : ℕ} (t : Fin d → ℝ) :
    Measurable (readNeighbor t) :=
  measurable_select ((measurable_neighbor t).comp measurable_fst)
    (fun g (x : Suspension d) => x.2 g)
    (fun g => (measurable_pi_apply g).comp measurable_snd)

private lemma neighbor_carry_one (u : PhaseCoordinate) (a : ℝ) :
    (if Int.fract (u.1 + a) < Int.fract a then (-1 : ℤ) else 0) +
      ⌊u.1 + a⌋ = ⌊a⌋ := by
  have hu0 : 0 ≤ u.1 := u.2.1
  have hu1 : u.1 < 1 := u.2.2
  have hlo : ⌊a⌋ ≤ ⌊u.1 + a⌋ := Int.floor_mono (by linarith)
  have hhi : ⌊u.1 + a⌋ < ⌊a⌋ + 2 := by
    apply Int.floor_lt.mpr
    push_cast
    linarith [Int.lt_floor_add_one a]
  by_cases he : ⌊u.1 + a⌋ = ⌊a⌋
  · have h : ¬ Int.fract (u.1 + a) < Int.fract a := by
      unfold Int.fract
      rw [he]
      linarith
    rw [if_neg h, zero_add, he]
  · have he' : ⌊u.1 + a⌋ = ⌊a⌋ + 1 := by omega
    have h : Int.fract (u.1 + a) < Int.fract a := by
      unfold Int.fract
      rw [he']
      push_cast
      linarith
    rw [if_pos h]
    omega

private lemma exact_neighbor_prediction {d k : ℕ}
    (A : Matrix (Fin d) (Fin k) ℝ) (s : Lat k) (x : Suspension d) :
    readNeighbor (fun i => Int.fract (linearValue A s i))
        (actZ (columnAction A) s x) =
      originBit (actZ axisAction (floorProj A s) x) := by
  rw [columnAction_actZ, originBit_axis]
  let v := linearValue A s
  have he : neighbor (fun i => Int.fract (v i)) (rotateVec v x.1) +
      carryVec v x.1 = floorProj A s := by
    funext i
    exact neighbor_carry_one (x.1 i) (v i)
  change x.2 (neighbor (fun i => Int.fract (v i)) (rotateVec v x.1) +
    carryVec v x.1) = x.2 (floorProj A s)
  rw [he]

private lemma binary_small_entropy {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Y : X → Fin 2, Measurable Y →
      (μ {x | Y x ≠ 0}).toReal < δ → shannonEntropy μ Y < ε := by
  let H : ℝ → ℝ := fun p => Real.negMulLog (1 - p) + Real.negMulLog p
  have hH : Continuous H :=
    (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id)).add
      Real.continuous_negMulLog
  have hzero : H 0 = 0 := by simp [H, Real.negMulLog]
  have ht : Tendsto H (𝓝 0) (𝓝 0) := by
    simpa only [hzero] using hH.tendsto 0
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (ht (gt_mem_nhds hε))
  refine ⟨δ, hδ, ?_⟩
  intro Y hY hp
  let s : Set X := {x | Y x ≠ 0}
  have hs : MeasurableSet s := (hY (measurableSet_singleton 0)).compl
  have h0 : Y ⁻¹' {0} = sᶜ := by
    ext x
    simp [s]
  have h1 : Y ⁻¹' {1} = s := by
    ext x
    change Y x = 1 ↔ Y x ≠ 0
    omega
  have hc : (μ sᶜ).toReal = 1 - (μ s).toReal := by
    rw [measure_compl hs (measure_ne_top μ s), measure_univ,
      ENNReal.toReal_sub_of_le (prob_le_one (μ := μ)) ENNReal.one_ne_top,
      ENNReal.toReal_one]
  have hin : (μ s).toReal ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
    exact hp
  have hlt : H (μ s).toReal < ε := hball hin
  rw [shannonEntropy, Fin.sum_univ_two, h0, h1, hc]
  exact hlt

private lemma entropy_of_prediction_error {X : Type*} [m₀ : MeasurableSpace X]
    {N : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    (Y : X → Fin 2) (Z : X → Fin N) (g : Fin N → Fin 2)
    (hY : Measurable Y) (hZ : Measurable Z) :
    condEntropySubalg μ (MeasurableSpace.comap Z ⊤ ⊔ ⊥) Y ≤
      shannonEntropy μ (fun x => Y x - g (Z x)) := by
  classical
  let E : X → Fin 2 := fun x => Y x - g (Z x)
  let P : X → Fin 2 × Fin N := fun x => (E x, Z x)
  let f : Fin 2 × Fin N → Fin 2 × Fin N :=
    fun p => (p.1 + g p.2, p.2)
  have hE : Measurable E := by
    have hm : Measurable (fun p : Fin 2 × Fin N => p.1 - g p.2) :=
      measurable_of_countable _
    exact hm.comp (hY.prodMk hZ)
  have hEf : ∀ a, MeasurableSet (E ⁻¹' {a}) :=
    fun a => hE (measurableSet_singleton a)
  have hZf : ∀ b, MeasurableSet (Z ⁻¹' {b}) :=
    fun b => hZ (measurableSet_singleton b)
  have hYf : ∀ a, MeasurableSet (Y ⁻¹' {a}) :=
    fun a => hY (measurableSet_singleton a)
  have hP : ∀ p, MeasurableSet (P ⁻¹' {p}) :=
    entropy_pair_fibers E Z hEf hZf
  have he : (fun x => (Y x, Z x)) = f ∘ P := by
    funext x
    simp [f, P, E]
  have hle : shannonEntropy μ (fun x => (Y x, Z x)) ≤
      shannonEntropy μ E + shannonEntropy μ Z := by
    rw [he]
    exact (shannonEntropy_comp_le μ P hP f).trans
      (shannonEntropy_pair_le_add μ E Z hEf hZf)
  have hchain := condEntropySubalg_pair_eq μ
    (show (⊥ : MeasurableSpace X) ≤ m₀ from bot_le) Y Z hYf hZf
  rw [condEntropySubalg_bot μ _ (entropy_pair_fibers Y Z hYf hZf),
    condEntropySubalg_bot μ Z hZf] at hchain
  change condEntropySubalg μ (MeasurableSpace.comap Z ⊤ ⊔ ⊥) Y ≤ shannonEntropy μ E
  linarith

private lemma threshold_difference {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (u : X → ℝ) (hu : Measurable u)
    (a b : ℝ) :
    (μ {x | (if u x < a then (-1 : ℤ) else 0) ≠
      (if u x < b then (-1 : ℤ) else 0)}).toReal =
      |(μ {x | u x < a}).toReal - (μ {x | u x < b}).toReal| := by
  have hone : ∀ r t : ℝ, r ≤ t →
      (μ {x | (if u x < r then (-1 : ℤ) else 0) ≠
        (if u x < t then (-1 : ℤ) else 0)}).toReal =
        (μ {x | u x < t}).toReal - (μ {x | u x < r}).toReal := by
    intro r t hrt
    let A : Set X := {x | u x < r}
    let B : Set X := {x | u x < t}
    have hA : MeasurableSet A := measurableSet_lt hu measurable_const
    have hsub : A ⊆ B := fun _ hx => lt_of_lt_of_le hx hrt
    have he : {x | (if u x < r then (-1 : ℤ) else 0) ≠
        (if u x < t then (-1 : ℤ) else 0)} = B \ A := by
      ext x
      by_cases hr : u x < r
      · have ht : u x < t := hr.trans_le hrt
        simp [A, B, hr, ht]
      · by_cases ht : u x < t <;> simp [A, B, hr, ht]
    rw [he, measure_diff hsub hA.nullMeasurableSet (measure_ne_top μ A),
      ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top μ B)]
  rcases le_total a b with hab | hba
  · have hmono : (μ {x | u x < a}).toReal ≤ (μ {x | u x < b}).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ _)
        (measure_mono (fun _ hx => lt_of_lt_of_le hx hab))
    rw [hone a b hab, abs_of_nonpos (sub_nonpos.mpr hmono)]
    ring
  · have hmono : (μ {x | u x < b}).toReal ≤ (μ {x | u x < a}).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ _)
        (measure_mono (fun _ hx => lt_of_lt_of_le hx hba))
    have he : {x | (if u x < a then (-1 : ℤ) else 0) ≠
        (if u x < b then (-1 : ℤ) else 0)} =
        {x | (if u x < b then (-1 : ℤ) else 0) ≠
        (if u x < a then (-1 : ℤ) else 0)} := by
      ext x
      exact ne_comm
    rw [he, hone b a hba, abs_of_nonneg (sub_nonneg.mpr hmono)]

private lemma finite_threshold_net {d : ℕ} (μ : Measure (Suspension d))
    [IsProbabilityMeasure μ] (δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (t : (Fin d → Fin (n + 1)) → Fin d → ℝ),
      ∀ a : Fin d → ℝ, ∃ j : Fin d → Fin (n + 1),
        (μ {x | readNeighbor a x ≠ readNeighbor (t j) x}).toReal < δ := by
  classical
  obtain ⟨n, hn⟩ := exists_nat_gt ((d : ℝ) / δ)
  have hn0 : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  have hsmall : (d : ℝ) * (1 / (n : ℝ)) < δ := by
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ hn0]
    have h := (div_lt_iff₀ hδ).mp hn
    simpa [mul_comm] using h
  let U : Fin d → Suspension d → ℝ := fun i x => (x.1 i).1
  have hU : ∀ i, Measurable (U i) := fun i =>
    measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_fst)
  let p : Fin d → ℝ → ℝ := fun i r => (μ {x | U i x < r}).toReal
  have hp0 : ∀ i r, 0 ≤ p i r := fun _ _ => ENNReal.toReal_nonneg
  have hp1 : ∀ i r, p i r ≤ 1 := by
    intro i r
    simpa [p] using ENNReal.toReal_mono ENNReal.one_ne_top
      (prob_le_one (μ := μ) (s := {x | U i x < r}))
  let code : (Fin d → ℝ) → Fin d → Fin (n + 1) := fun a i =>
    ⟨⌊p i (a i) * (n : ℝ)⌋₊, by
      apply Nat.lt_succ_of_le
      apply Nat.floor_le_of_le
      simpa using mul_le_mul_of_nonneg_right (hp1 i (a i)) hn0.le⟩
  have hex : ∀ j : Fin d → Fin (n + 1), ∃ b : Fin d → ℝ,
      ∀ a, code a = j → code b = code a := by
    intro j
    by_cases hj : ∃ a, code a = j
    · obtain ⟨a, ha⟩ := hj
      exact ⟨a, fun b hb => ha.trans hb.symm⟩
    · exact ⟨0, fun a ha => False.elim (hj ⟨a, ha⟩)⟩
  let t := fun j => Classical.choose (hex j)
  refine ⟨n, t, ?_⟩
  intro a
  let b := t (code a)
  have he : code b = code a := Classical.choose_spec (hex (code a)) a rfl
  have hclose : ∀ i, |p i (a i) - p i (b i)| ≤ 1 / (n : ℝ) := by
    intro i
    have hi : ⌊p i (b i) * (n : ℝ)⌋₊ = ⌊p i (a i) * (n : ℝ)⌋₊ :=
      congrArg Fin.val (congrFun he i)
    have ha₁ := Nat.floor_le (mul_nonneg (hp0 i (a i)) hn0.le)
    have hb₁ := Nat.floor_le (mul_nonneg (hp0 i (b i)) hn0.le)
    have ha₂ := Nat.lt_floor_add_one (p i (a i) * (n : ℝ))
    have hb₂ := Nat.lt_floor_add_one (p i (b i) * (n : ℝ))
    rw [hi] at hb₁ hb₂
    rw [le_div_iff₀ hn0, ← abs_of_pos hn0, ← abs_mul]
    rw [abs_le]
    constructor <;> linarith
  let E : Fin d → Set (Suspension d) := fun i =>
    {x | (if U i x < a i then (-1 : ℤ) else 0) ≠
      (if U i x < b i then (-1 : ℤ) else 0)}
  have hE : ∀ i, (μ (E i)).toReal ≤ 1 / (n : ℝ) := by
    intro i
    change (μ {x | (if U i x < a i then (-1 : ℤ) else 0) ≠
      (if U i x < b i then (-1 : ℤ) else 0)}).toReal ≤ _
    rw [threshold_difference μ (U i) (hU i)]
    exact hclose i
  have hsub : {x | readNeighbor a x ≠ readNeighbor b x} ⊆ ⋃ i, E i := by
    intro x hx
    by_contra h
    have hcoord : ∀ i, x ∉ E i := fun i hi => h (Set.mem_iUnion.mpr ⟨i, hi⟩)
    have heq : neighbor a x.1 = neighbor b x.1 := by
      funext i
      exact not_ne_iff.mp (hcoord i)
    exact hx (congrArg x.2 heq)
  have hsum : μ {x | readNeighbor a x ≠ readNeighbor b x} ≤
      ∑ i : Fin d, μ (E i) := by
    apply (measure_mono hsub).trans
    simpa only [tsum_fintype] using measure_iUnion_le E
  have hfin : (∑ i : Fin d, μ (E i)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ => measure_ne_top μ _
  refine ⟨code a, ?_⟩
  change (μ {x | readNeighbor a x ≠ readNeighbor b x}).toReal < δ
  calc
    (μ {x | readNeighbor a x ≠ readNeighbor b x}).toReal ≤
        (∑ i : Fin d, μ (E i)).toReal := ENNReal.toReal_mono hfin hsum
    _ = ∑ i : Fin d, (μ (E i)).toReal :=
      ENNReal.toReal_sum (fun i _ => measure_ne_top μ _)
    _ ≤ ∑ _i : Fin d, 1 / (n : ℝ) :=
      Finset.sum_le_sum fun i _ => hE i
    _ = (d : ℝ) * (1 / (n : ℝ)) := by simp
    _ < δ := hsmall

private lemma suspension_prediction {d k : ℕ}
    (μ : Measure (Suspension d)) [IsProbabilityMeasure μ]
    (hmp : ∀ v : Fin d → ℝ, MeasurePreserving (moveEquiv v) μ μ)
    (A : Matrix (Fin d) (Fin k) ℝ) :
    UniformSitePrediction μ (columnAction A) axisAction ⊥ A originBit := by
  classical
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := binary_small_entropy μ ε hε
  obtain ⟨n, t, ht⟩ := finite_threshold_net μ δ hδ
  let J := Fin d → Fin (n + 1)
  let e := Fintype.equivFin (J → Fin 2)
  let β : Suspension d → Fin (Fintype.card (J → Fin 2)) :=
    fun x => e (fun j => readNeighbor (t j) x)
  have hβ : Measurable β := by
    have he : Measurable e := measurable_of_countable _
    have hreads : Measurable (fun x : Suspension d =>
        fun j : J => readNeighbor (t j) x) := by
      apply measurable_pi_lambda
      intro j
      exact measurable_readNeighbor (t j)
    exact he.comp hreads
  refine ⟨Fintype.card (J → Fin 2), β,
    fun b => hβ (measurableSet_singleton b), ?_⟩
  intro s
  let a : Fin d → ℝ := fun i => Int.fract (linearValue A s i)
  obtain ⟨j, hj⟩ := ht a
  let g : Fin (Fintype.card (J → Fin 2)) → Fin 2 := fun b => e.symm b j
  let R := actZ (columnAction A) s
  let Z := fun x => β (R x)
  let Y := fun x => originBit (actZ axisAction (floorProj A s) x)
  let E := fun x => Y x - g (Z x)
  have hR : MeasurePreserving R μ μ := by
    have he : R = (moveEquiv (linearValue A s) : Suspension d → Suspension d) := by
      funext x
      exact columnAction_actZ A s x
    rw [he]
    exact hmp _
  have hY : Measurable Y :=
    originBit_measurable.comp (measurable_actZ axisAction (floorProj A s))
  have hZ : Measurable Z := hβ.comp hR.measurable
  have hE : Measurable E := by
    have hf : Measurable (fun p : Fin 2 × Fin (Fintype.card (J → Fin 2)) =>
        p.1 - g p.2) := measurable_of_countable _
    exact hf.comp (hY.prodMk hZ)
  have hdecode : ∀ x, g (Z x) = readNeighbor (t j) (R x) := by
    intro x
    simp [g, Z, β]
  have htruth : ∀ x, Y x = readNeighbor a (R x) :=
    fun x => (exact_neighbor_prediction A s x).symm
  let B : Set (Suspension d) := {x | readNeighbor a x ≠ readNeighbor (t j) x}
  have hB : MeasurableSet B :=
    (measurableSet_eq_fun (measurable_readNeighbor a)
      (measurable_readNeighbor (t j))).compl
  have he : {x | E x ≠ 0} = R ⁻¹' B := by
    ext x
    change Y x - g (Z x) ≠ 0 ↔ readNeighbor a (R x) ≠ readNeighbor (t j) (R x)
    rw [htruth, hdecode, sub_ne_zero]
  have hmass : (μ {x | E x ≠ 0}).toReal < δ := by
    rw [he, hR.measure_preimage hB.nullMeasurableSet]
    exact hj
  exact (entropy_of_prediction_error μ Y Z g hY hZ).trans_lt
    (hsmall E hE hmass)

/-- Theorem 4.2 (`sim:thm:simplexrank`), sharpness converse (proved from Lean's three standard
axioms alone):
if `¬ SeparatesVertices A` (`d ≥ 1`, `k ≥ 1`), then there exists a probability space `(X, μ)`
with commuting `ℤ^k`-action `S` and `ℤ^d`-action `T` (which commute with each other) and a binary
observation `α : X → Fin 2` satisfying both (4.1) and (4.2) with trivial `m = ⊥`, while
`L^{-d} H(⋁_{v ∈ Q_L^d} T^v α | ⊥) = log 2 > 0` for every `L ≥ 1`. -/
theorem theorem_4_2_sharpness {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (A : Matrix (Fin d) (Fin k) ℝ) (hnotsep : ¬ SeparatesVertices A) :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (S : Fin k → X ≃ᵐ X) (T : Fin d → X ≃ᵐ X) (α : X → Fin 2),
      (∀ j, MeasurePreserving (S j) μ μ) ∧
      (∀ i j x, S i (S j x) = S j (S i x)) ∧
      (∀ i, MeasurePreserving (T i) μ μ) ∧
      (∀ i j x, T i (T j x) = T j (T i x)) ∧
      (∀ j i x, S j (T i x) = T i (S j x)) ∧
      (∀ a : Fin 2, MeasurableSet (α ⁻¹' {a})) ∧
      SparsePartitionZeroEntropy μ S ∧
      UniformSitePrediction μ S T ⊥ A α ∧
      ∀ L : ℕ, 1 ≤ L →
        ((L : ℝ) ^ d)⁻¹ * condEntropySubalg μ ⊥ (joinObs T (latticeCube d L) α) = Real.log 2 := by
  classical
  obtain ⟨ρ, hρ, hrot⟩ := phase_probability d
  obtain ⟨ν, hν, hshift, hfair⟩ := fair_probability d
  letI : IsProbabilityMeasure ρ := hρ
  letI : IsProbabilityMeasure ν := hν
  let μ := ρ.prod ν
  have hmp : ∀ v : Fin d → ℝ, MeasurePreserving (moveEquiv v) μ μ :=
    move_preserving ρ ν hrot hshift
  refine ⟨Suspension d, inferInstance, μ, inferInstance,
    columnAction A, axisAction, originBit, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact hmp (fun i => A i j)
  · intro i j x
    exact move_comm (fun r => A r i) (fun r => A r j) x
  · intro i
    exact hmp (fun r => if r = i then 1 else 0)
  · intro i j x
    exact move_comm (fun r => if r = i then 1 else 0)
      (fun r => if r = j then 1 else 0) x
  · intro j i x
    exact move_comm (fun r => A r j) (fun r => if r = i then 1 else 0) x
  · intro a
    exact originBit_measurable (measurableSet_singleton a)
  · apply sparse_of_linear_factor μ (columnAction A) A hnotsep
    intro s t he
    funext x
    rw [columnAction_actZ, columnAction_actZ, he]
  · exact suspension_prediction μ hmp A
  · exact suspension_cube_entropy ρ ν hfair

end SimplexParity
end
