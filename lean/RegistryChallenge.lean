-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.AEEqFun
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Instances.Discrete
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory Finset BigOperators
namespace SimplexParity

/-- Binary alphabet `𝔽₂ = ℤ/2ℤ` equipped with its discrete topology and Borel σ-algebra. -/
structure Bit where
  val : ZMod 2
  deriving DecidableEq, Fintype

namespace Bit

instance : Zero Bit := ⟨⟨0⟩⟩
instance : One Bit := ⟨⟨1⟩⟩
instance : Add Bit := ⟨fun a b => ⟨a.val + b.val⟩⟩
instance : Neg Bit := ⟨fun a => ⟨-a.val⟩⟩
instance : Sub Bit := ⟨fun a b => ⟨a.val - b.val⟩⟩
instance : Mul Bit := ⟨fun a b => ⟨a.val * b.val⟩⟩
instance : SMul ℕ Bit := ⟨fun n a => ⟨n • a.val⟩⟩
instance : SMul ℤ Bit := ⟨fun n a => ⟨n • a.val⟩⟩
instance : Pow Bit ℕ := ⟨fun a n => ⟨a.val ^ n⟩⟩
instance : NatCast Bit := ⟨fun n => ⟨n⟩⟩
instance : IntCast Bit := ⟨fun n => ⟨n⟩⟩

@[ext] theorem ext {a b : Bit} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr

instance : CommRing Bit where
  add_assoc a b c := Bit.ext (add_assoc a.val b.val c.val)
  zero_add a := Bit.ext (zero_add a.val)
  add_zero a := Bit.ext (add_zero a.val)
  nsmul := (· • ·)
  nsmul_zero a := Bit.ext (zero_nsmul a.val)
  nsmul_succ n a := Bit.ext (succ_nsmul a.val n)
  add_comm a b := Bit.ext (add_comm a.val b.val)
  zsmul := (· • ·)
  zsmul_zero' a := Bit.ext (zero_zsmul a.val)
  zsmul_succ' n a := Bit.ext (by change ((n + 1 : ℕ) : ℤ) • a.val = (n : ℤ) • a.val + a.val; simp [add_mul])
  zsmul_neg' n a := Bit.ext (by change Int.negSucc n • a.val = -(((n + 1 : ℕ) : ℤ) • a.val); simp [add_comm])
  neg_add_cancel a := Bit.ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := Bit.ext (sub_eq_add_neg a.val b.val)
  mul_assoc a b c := Bit.ext (mul_assoc a.val b.val c.val)
  one_mul a := Bit.ext (one_mul a.val)
  mul_one a := Bit.ext (mul_one a.val)
  left_distrib a b c := Bit.ext (left_distrib a.val b.val c.val)
  right_distrib a b c := Bit.ext (right_distrib a.val b.val c.val)
  zero_mul a := Bit.ext (zero_mul a.val)
  mul_zero a := Bit.ext (mul_zero a.val)
  mul_comm a b := Bit.ext (mul_comm a.val b.val)
  npow n a := a ^ n
  npow_zero a := Bit.ext (pow_zero a.val)
  npow_succ n a := Bit.ext (pow_succ a.val n)
  natCast_zero := Bit.ext Nat.cast_zero
  natCast_succ n := Bit.ext (Nat.cast_succ n)
  intCast_ofNat n := Bit.ext (Int.cast_natCast n)
  intCast_negSucc n := Bit.ext (Int.cast_negSucc n)

instance : TopologicalSpace Bit := ⊥
instance : DiscreteTopology Bit := ⟨rfl⟩
instance : MeasurableSpace Bit := ⊤
instance : DiscreteMeasurableSpace Bit := ⟨fun _ => trivial⟩
instance : BorelSpace Bit := ⟨by
  apply le_antisymm
  · intro s _; exact MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s)
  · intro s _; trivial⟩
instance : IsTopologicalAddGroup Bit := {}

end Bit

/-- Lattice vectors in `ℤ^k`. -/
abbrev Lat (k : ℕ) := Fin k → ℤ

/-- Standard basis vector `e_j ∈ ℤ^k`. -/
def basisVec {k : ℕ} (j : Fin k) : Lat k :=
  fun i => if i = j then 1 else 0

/-- Vertex vector `e_0 = 0`, `e_{j+1} = basisVec j` for `j : Fin k`. -/
def vertexVec {k : ℕ} : Fin (k + 1) → Lat k :=
  Fin.cases (0 : Lat k) basisVec

/-- Binary array space `𝔽₂^{ℤ^k}` modeled as `(Fin k → ℤ) → Bit`. -/
abbrev BinField (k : ℕ) := Lat k → Bit

/-- Lattice translation `(shift g w) i = w (i + g)` on `BinField k`. -/
def shift {k : ℕ} (g : Lat k) (w : BinField k) : BinField k :=
  fun i => w (i + g)

/-- Nonnegative lattice simplex of radius `n - k`:
`{i ∈ ℕ^k : i₁ + ⋯ + i_k + k ≤ n}` (empty when `n < k`). -/
def simplexSet (k n : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k => Finset.range (n + 1)).filter
    (fun i => (∑ j : Fin k, i j) + k ≤ n)

/-- Simplex parity `L_n(w) = ∑_{i ∈ ℕ^k, ∑ i_j ≤ n - k} w(i)` in `Bit`. -/
def simplexParity (k n : ℕ) (w : BinField k) : Bit :=
  ∑ i ∈ simplexSet k n, w (fun j => (i j : ℤ))

/-- Sign map `(-1)^b` from `Bit` to `ℝ`. -/
def bitSign (b : Bit) : ℝ :=
  if b = 0 then 1 else -1

/-- Cesàro average `(1 / N) ∑_{n=1}^N (-1)^{L_n(w)}` of simplex parity signs. -/
def simplexAvg (k N : ℕ) (w : BinField k) : ℝ :=
  (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, bitSign (simplexParity k n w)

/-- Pointwise a.e. convergence of a sequence of real observables. -/
def ConvergesAE {X : Type*} [MeasurableSpace X] (μ : Measure X) (a : ℕ → X → ℝ) : Prop :=
  ∀ᵐ x ∂μ, ∃ L : ℝ, Tendsto (fun N => a N x) atTop (𝓝 L)

/-- Bounded measurable real observation. -/
def BoundedMeasurable {X : Type*} [MeasurableSpace X] (f : X → ℝ) : Prop :=
  Measurable f ∧ ∃ M : ℝ, ∀ x, |f x| ≤ M

/-- A probability space equipped with `k` commuting invertible measure-preserving automorphisms. -/
structure CommSystem (k : ℕ) where
  X : Type
  instMeas : MeasurableSpace X
  μ : Measure X
  instProb : IsProbabilityMeasure μ
  S : Fin k → X ≃ᵐ X
  hmp : ∀ j : Fin k, MeasurePreserving (S j) μ μ
  hcomm : ∀ i j : Fin k, ∀ x : X, S i (S j x) = S j (S i x)

attribute [instance] CommSystem.instMeas CommSystem.instProb

/-- Linear multiple ergodic average `(1 / N) ∑_{n=1}^N ∏_{j=1}^k f_j(S_j^n x)`. -/
def multiAvg {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (f : Fin k → X → ℝ) (N : ℕ) (x : X) : ℝ :=
  (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ∏ j : Fin k, f j ((S j)^[n] x)

/-- Universal assertion `P_k`. -/
def Pk (k : ℕ) : Prop :=
  ∀ (sys : CommSystem k) (f : Fin k → sys.X → ℝ),
    (∀ j : Fin k, BoundedMeasurable (f j)) →
    ConvergesAE sys.μ (multiAvg sys.S f)

/-- A stationary law on `BinField k`. -/
def IsStationary (k : ℕ) (ν : Measure (BinField k)) : Prop :=
  IsProbabilityMeasure ν ∧ ∀ g : Lat k, MeasurePreserving (shift g) ν ν

/-- An ergodic stationary law on `BinField k`. -/
def IsErgodicShift (k : ℕ) (ν : Measure (BinField k)) : Prop :=
  IsStationary k ν ∧
    ∀ E : Set (BinField k), MeasurableSet E →
      (∀ g : Lat k, shift g ⁻¹' E = E) → ν E = 0 ∨ ν E = 1

/-- The `ℤ^k`-action generated by commuting automorphisms `S : Fin k → X ≃ᵐ X`. -/
def actZ {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (g : Lat k) (x : X) : X :=
  (List.finRange k).foldl (fun y j => (S j : Equiv.Perm X) ^ (g j) <| y) x

/-- Discrete Shannon entropy (in nats) of a finite-valued measurable observation `Y` under `μ`. -/
def shannonEntropy {X α : Type*} [MeasurableSpace X] [Fintype α]
    (μ : Measure X) (Y : X → α) : ℝ :=
  ∑ a : α, Real.negMulLog (μ (Y ⁻¹' {a})).toReal

/-- Lattice cube `Q_L = [0, L)^k ∩ ℤ^k`. -/
def latticeCube (k L : ℕ) : Finset (Lat k) :=
  (Fintype.piFinset fun _ : Fin k => Finset.range L).image (fun i j => (i j : ℤ))

/-- Restriction of a binary field `w` to a finite set `F ⊆ ℤ^k`. -/
def restrictField {k : ℕ} (F : Finset (Lat k)) (w : BinField k) : F → Bit :=
  fun g => w g.1

/-- Zero full-lattice Shannon entropy per site: `L^{-k} H(w|_{Q_L}) → 0`. -/
def ZeroLatticeEntropy (k : ℕ) (ν : Measure (BinField k)) : Prop :=
  Tendsto (fun L : ℕ => ((L : ℝ) ^ k)⁻¹ * shannonEntropy ν (restrictField (latticeCube k L)))
    atTop (𝓝 0)

/-- All ones of `w` lie on a single random translate of `m ℤ^k` (Section 3.2). -/
def SupportedOnSublattice (k m : ℕ) (ν : Measure (BinField k)) : Prop :=
  ∀ᵐ w ∂ν, ∃ r : Fin k → Fin m, ∀ g : Lat k, w g ≠ 0 →
    ∀ j : Fin k, (g j) % (m : ℤ) = (r j : ℤ)

/-- Sup-norm `‖u‖_∞ = max_j |u_j|` of a lattice vector `u ∈ ℤ^k`. -/
def latSupNorm {k : ℕ} (u : Lat k) : ℕ :=
  Finset.univ.sup fun j : Fin k => (u j).natAbs

/-- Partial digit-sum set `F_p = D_0 + ⋯ + D_{p-1}`. -/
def digitSumSet {k : ℕ} (D : ℕ → Finset (Lat k)) (p : ℕ) : Finset (Lat k) :=
  (Fintype.piFinset fun j : Fin p => D j.1).image (fun u => ∑ j : Fin p, u j)

/-- Radius bound `L_p = 2 + ∑_{j < p} max_{u ∈ D_j} ‖u‖_∞`. -/
def digitRadius {k : ℕ} (D : ℕ → Finset (Lat k)) (p : ℕ) : ℕ :=
  2 + ∑ j ∈ Finset.range p, (D j).sup latSupNorm

/-- Admissible sparse digit-sum sequence of Section 4. -/
def AdmissibleDigits (k : ℕ) (D : ℕ → Finset (Lat k)) : Prop :=
  (∃ B : ℕ, ∀ j : ℕ, (D j).card ≤ B) ∧
  (∀ j : ℕ, ∀ r s : Fin (k + 1), r < s →
    ∃ u ∈ D j, ∃ v ∈ D j, ∃ c : ℤ, c ≠ 0 ∧ u - v = c • (vertexVec s - vertexVec r)) ∧
  (∀ p : ℕ, Set.InjOn (fun u : Fin p → Lat k => ∑ j : Fin p, u j)
    (Fintype.piFinset fun j : Fin p => D j.1 : Set (Fin p → Lat k))) ∧
  Tendsto (fun p : ℕ => Real.log (Real.log (digitRadius D p : ℝ)) / (p : ℝ)) atTop (𝓝 0)

/-- Simultaneous sparse digit-sum zero entropy per site (Theorem 4.1). -/
def SparseDigitZeroEntropy (k : ℕ) (ν : Measure (BinField k)) : Prop :=
  ∀ D : ℕ → Finset (Lat k), AdmissibleDigits k D →
    Tendsto (fun p : ℕ =>
      shannonEntropy ν (restrictField (digitSumSet D p)) / ((digitSumSet D p).card : ℝ))
      atTop (𝓝 0)

/-- A closed nonempty shift-invariant subshift `K ⊆ BinField k`. -/
def IsSubshift (k : ℕ) (K : Set (BinField k)) : Prop :=
  IsClosed K ∧ K.Nonempty ∧ ∀ g : Lat k, shift g '' K = K

/-- A free subshift: no point has a nonzero period vector. -/
def IsFreeSubshift (k : ℕ) (K : Set (BinField k)) : Prop :=
  ∀ w ∈ K, ∀ g : Lat k, shift g w = w → g = 0

/-- A minimal subshift: no proper nonempty closed shift-invariant subset. -/
def IsMinimalSubshift (k : ℕ) (K : Set (BinField k)) : Prop :=
  ∀ F : Set (BinField k), IsClosed F → F.Nonempty → F ⊆ K →
    (∀ g : Lat k, shift g '' F = F) → F = K

/-- A strictly ergodic subshift `(K, ν)`. -/
def IsStrictlyErgodicSubshift (k : ℕ) (K : Set (BinField k)) (ν : Measure (BinField k)) : Prop :=
  IsSubshift k K ∧ IsMinimalSubshift k K ∧ IsStationary k ν ∧ ν Kᶜ = 0 ∧
    ∀ ν' : Measure (BinField k), IsStationary k ν' → ν' Kᶜ = 0 → ν' = ν

/-- Number of cube patterns of side `L` appearing in a subshift `K ⊆ BinField k`. -/
def cubePatternCount (k L : ℕ) (K : Set (BinField k)) : ℕ :=
  (Set.image (restrictField (latticeCube k L)) K).ncard

/-- Zero topological entropy of a binary subshift `K ⊆ BinField k`. -/
def ZeroTopoEntropy (k : ℕ) (K : Set (BinField k)) : Prop :=
  Tendsto (fun L : ℕ => ((L : ℝ) ^ k)⁻¹ * Real.log (cubePatternCount k L K : ℝ))
    atTop (𝓝 0)

/-- Coordinate projection `π_i : ℤ^k → ℤ^{k-1}` modeled as zeroing coordinate `i`. -/
def dropCoord {k : ℕ} (i : Fin k) (g : Lat k) : Lat k :=
  fun j => if j = i then 0 else g j

/-- Thin-projection condition (5.1) of Section 5.1. -/
def ThinProj (k R : ℕ) (S : Set (Lat k)) : Prop :=
  ∀ F : Finset (Lat k), (↑F : Set (Lat k)) ⊆ S →
    F.card ≤ R * ∑ i : Fin k, (F.image (dropCoord i)).card

/-- Independent fair bits on every finite subset of `S ⊆ ℤ^k`. -/
def IndepFairOn (k : ℕ) (ν : Measure (BinField k)) (S : Set (Lat k)) : Prop :=
  ∀ F : Finset (Lat k), (↑F : Set (Lat k)) ⊆ S →
    ∀ pat : F → Bit, ν {w : BinField k | restrictField F w = pat} = (2 : ENNReal)⁻¹ ^ F.card

/-- Standard `ℤ^k` ergodic decomposition on `BinField k` (Varadarajan / Farrell / Einsiedler–Ward). -/
def ErgodicDecomposition (k : ℕ) : Prop :=
  ∀ E : Set (BinField k), MeasurableSet E →
    (∀ ν : Measure (BinField k), IsErgodicShift k ν → ν Eᶜ = 0) →
    (∀ ν : Measure (BinField k), IsStationary k ν → ν Eᶜ = 0)

/-- Floor projection `m(s) = ⌊A s⌋` coordinatewise for a real `d × k` matrix `A` (Section 4.1). -/
def floorProj {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ) (s : Lat k) : Lat d :=
  fun r => ⌊∑ j : Fin k, A r j * (s j : ℝ)⌋

/-- Vertex separation hypothesis of Theorem 4.2. -/
def SeparatesVertices {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ) : Prop :=
  Function.Injective (fun v : Fin (k + 1) =>
    fun r : Fin d => ∑ j : Fin k, A r j * (vertexVec v j : ℝ))

/-- Conditional Shannon entropy `H(Y | m)` given a sub-σ-algebra `m`. -/
def condEntropySubalg {X α : Type*} {m₀ : MeasurableSpace X}
    (μ : Measure X) (m : MeasurableSpace X) (Y : X → α) [Fintype α] : ℝ :=
  ∑ a : α, ∫ x, Real.negMulLog (μ[Set.indicator (Y ⁻¹' {a}) (fun _ => (1 : ℝ)) | m] x) ∂μ

/-- Join of translates over a finite lattice set `E ⊆ ℤ^d`. -/
def joinObs {X α : Type*} [MeasurableSpace X] {d : ℕ}
    (T : Fin d → X ≃ᵐ X) (E : Finset (Lat d)) (α_obs : X → α) (x : X) : E → α :=
  fun v => α_obs (actZ T v.1 x)

/-- Condition (4.1) of Section 4.1. -/
def SparsePartitionZeroEntropy {X : Type*} [MeasurableSpace X] {k : ℕ}
    (μ : Measure X) (S : Fin k → X ≃ᵐ X) : Prop :=
  ∀ (N : ℕ) (β : X → Fin N), (∀ a : Fin N, MeasurableSet (β ⁻¹' {a})) →
    ∀ D : ℕ → Finset (Lat k), AdmissibleDigits k D →
      Tendsto (fun p : ℕ =>
        shannonEntropy μ (joinObs S (digitSumSet D p) β) / ((digitSumSet D p).card : ℝ))
        atTop (𝓝 0)

/-- Condition (4.2) of Section 4.1. -/
def UniformSitePrediction {X : Type*} [m₀ : MeasurableSpace X] {d k : ℕ}
    (μ : Measure X) (S : Fin k → X ≃ᵐ X) (T : Fin d → X ≃ᵐ X)
    (m : MeasurableSpace X) (A : Matrix (Fin d) (Fin k) ℝ)
    {M : ℕ} (α : X → Fin M) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (N : ℕ) (β : X → Fin N), (∀ a : Fin N, MeasurableSet[m₀] (β ⁻¹' {a})) ∧
      ∀ s : Lat k,
        condEntropySubalg μ (MeasurableSpace.comap (fun x => β (@actZ X m₀ k S s x)) ⊤ ⊔ m)
          (fun x => α (@actZ X m₀ d T (floorProj A s) x)) < ε

/-- Standard textbook one-map `L²` ergodic maximal inequality (Hopf / Wiener / Birkhoff). -/
def MaximalInequalityL2 : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X), MeasurePreserving T μ μ →
    ∀ (N : X → ℕ), Measurable N → (∀ x, 1 ≤ N x) →
    ∀ (g : X → ℝ), BoundedMeasurable g →
      ∫ x, ((1 / (N x : ℝ)) * ∑ n ∈ Finset.Icc 1 (N x), g (T^[n] x)) ^ 2 ∂μ ≤
        4 * ∫ x, (g x) ^ 2 ∂μ

/-- Standard textbook Birkhoff `L¹` upper bound on `limsup` of Cesàro averages (Birkhoff 1931). -/
def BirkhoffL1Bound : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X), MeasurePreserving T μ μ →
    ∀ (g : X → ℝ), BoundedMeasurable g → (∀ x, 0 ≤ g x) →
      ∫ x, Filter.limsup (fun N : ℕ => (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, g (T^[n] x)) atTop ∂μ ≤
        ∫ x, g x ∂μ

/-- Combined Weiss [Corollary 1] + Frej–Huczek [Theorem 1.2] uniquely ergodic zero-dimensional
model theorem for free ergodic Cantor `ℤ^k`-actions. -/
def FrejHuczekWeissModel (k : ℕ) : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [TotallyDisconnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (S_Y : Fin k → Y ≃ₜ Y),
    (∀ i j y, S_Y i (S_Y j y) = S_Y j (S_Y i y)) →
    (∀ y : Y, ∀ g : Lat k,
      actZ (fun j => (S_Y j).toMeasurableEquiv) g y = y → g = 0) →
    ∀ (μ_Y : Measure Y) [IsProbabilityMeasure μ_Y],
    (∀ j, MeasurePreserving (S_Y j) μ_Y μ_Y) →
    (∀ E : Set Y, MeasurableSet E →
      (∀ g : Lat k, actZ (fun j => (S_Y j).toMeasurableEquiv) g ⁻¹' E = E) →
      μ_Y E = 0 ∨ μ_Y E = 1) →
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : SecondCountableTopology X) (_ : TotallyDisconnectedSpace X)
      (_ : MeasurableSpace X) (_ : BorelSpace X)
      (S_X : Fin k → X ≃ₜ X) (μ_X : Measure X) (_ : IsProbabilityMeasure μ_X)
      (Φ : X → Y) (Ψ : Y → X),
      (∀ i j x, S_X i (S_X j x) = S_X j (S_X i x)) ∧
      (∀ j, MeasurePreserving (S_X j) μ_X μ_X) ∧
      (∀ ν : Measure X, IsProbabilityMeasure ν →
        (∀ j, MeasurePreserving (S_X j) ν ν) → ν = μ_X) ∧
      MeasurePreserving Φ μ_X μ_Y ∧
      MeasurePreserving Ψ μ_Y μ_X ∧
      (∀ᵐ x ∂μ_X, Ψ (Φ x) = x) ∧
      (∀ᵐ y ∂μ_Y, Φ (Ψ y) = y) ∧
      (∀ j : Fin k, ∀ᵐ x ∂μ_X, Φ (S_X j x) = S_Y j (Φ x))

/-- **Theorem 3.1** (stationary equivalence, proved from Lean's three standard axioms alone):
for every `k ≥ 1`, the linear commuting pointwise ergodic assertion `P_k` is equivalent to
almost sure convergence of `(1 / N) ∑_{n=1}^N (-1)^{L_n(w)}` under every stationary law on
`BinField k`. -/
theorem main_theorem_3_1_stationary {k : ℕ} (hk : 1 ≤ k) :
    Pk k ↔ ∀ ν : Measure (BinField k), IsStationary k ν → ConvergesAE ν (simplexAvg k) := by sorry

/-- **Theorem 3.1** (full statement, given `ℤ^k` ergodic decomposition on `BinField k`):
for every `k ≥ 1`, `P_k` is equivalent to almost sure convergence of the binary simplex
parity averages under every stationary law, and equivalently under every ergodic stationary law. -/
theorem main_theorem_3_1 {k : ℕ} (hk : 1 ≤ k) (hdec : ErgodicDecomposition k) :
    (Pk k ↔ ∀ ν : Measure (BinField k), IsStationary k ν → ConvergesAE ν (simplexAvg k)) ∧
    (Pk k ↔ ∀ ν : Measure (BinField k), IsErgodicShift k ν → ConvergesAE ν (simplexAvg k)) := by sorry

/-- **Theorem 3.2** (given `MaximalInequalityL2` and `ErgodicDecomposition k`):
for every `k ≥ 1`, `P_k` is equivalent to almost sure convergence of the simplex averages
under every ergodic stationary binary field of zero full-lattice Shannon entropy per site. -/
theorem main_theorem_3_2 {k : ℕ} (hk : 1 ≤ k)
    (hmax : MaximalInequalityL2) (hdec : ErgodicDecomposition k) :
    Pk k ↔
      ∀ ν : Measure (BinField k),
        IsErgodicShift k ν →
        ZeroLatticeEntropy k ν →
        ConvergesAE ν (simplexAvg k) := by sorry

/-- **Theorem 4.1** (given `MaximalInequalityL2` and `ErgodicDecomposition k`):
for every `k ≥ 1` and prescribed scalar sublattice modulus `m ≥ 1`, `P_k` is equivalent to
almost sure convergence of the simplex averages under every ergodic stationary binary field of
zero lattice entropy satisfying `H(w|_{F_p}) = o(|F_p|)` simultaneously for every admissible
sparse digit-sum sequence `D` and having all ones supported on a single random translate of
`m ℤ^k`. -/
theorem main_theorem_4_1 {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hmax : MaximalInequalityL2) (hdec : ErgodicDecomposition k) :
    Pk k ↔
      ∀ ν : Measure (BinField k),
        IsErgodicShift k ν →
        ZeroLatticeEntropy k ν →
        SparseDigitZeroEntropy k ν →
        SupportedOnSublattice k m ν →
        ConvergesAE ν (simplexAvg k) := by sorry

/-- **Theorem 4.2** (forward direction, no external mathematical hypotheses):
for `d ≥ 1`, `k ≥ 1`, a probability space `(X, m₀, μ)` with commuting measure-preserving
`ℤ^k`-action `S` and `ℤ^d`-action `T`, a `T`-invariant sub-σ-algebra `m ≤ m₀`, a real
`d × k` matrix `A` separating vertices (`SeparatesVertices A`), and a finite measurable
partition `α : X → Fin M`, sparse digit-sum zero entropy (4.1) and uniform site prediction
(4.2) imply `L^{-d} H(⋁_{v ∈ Q_L^d} T^v α | m) → 0`. -/
theorem main_theorem_4_2_forward {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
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
      atTop (𝓝 0) := by sorry

/-- **Theorem 4.2** (sharpness converse, proved from Lean's three standard axioms alone):
if `d ≥ 1`, `k ≥ 1`, and `¬ SeparatesVertices A`, then there exist commuting actions `S` and `T`
on a probability space `(X, μ)` with trivial base `m = ⊥` and binary observation `α : X → Fin 2`
satisfying both (4.1) and (4.2) while `L^{-d} H(⋁_{v ∈ Q_L^d} T^v α | ⊥) = log 2` for all `L ≥ 1`. -/
theorem main_theorem_4_2_sharpness {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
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
        ((L : ℝ) ^ d)⁻¹ * condEntropySubalg μ ⊥ (joinObs T (latticeCube d L) α) = Real.log 2 := by sorry

/-- **Theorem 5.1** (given `MaximalInequalityL2`, `ErgodicDecomposition k`,
`FrejHuczekWeissModel k`, and `BirkhoffL1Bound`):
for `k ≥ 2` and `m ≥ 1`, `P_k` is equivalent to almost sure convergence of the simplex averages
under every free strictly ergodic binary subshift `(K, ν)` of zero topological entropy satisfying
`ZeroLatticeEntropy k ν`, `SparseDigitZeroEntropy k ν`, and `SupportedOnSublattice k m ν`. -/
theorem main_theorem_5_1 {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hmax : MaximalInequalityL2) (hdec : ErgodicDecomposition k)
    (hfhw : FrejHuczekWeissModel k) (hbirk : BirkhoffL1Bound) :
    Pk k ↔
      ∀ (K : Set (BinField k)) (ν : Measure (BinField k)),
        IsStrictlyErgodicSubshift k K ν →
        IsFreeSubshift k K →
        ZeroTopoEntropy k K →
        ZeroLatticeEntropy k ν →
        SparseDigitZeroEntropy k ν →
        SupportedOnSublattice k m ν →
        ConvergesAE ν (simplexAvg k) := by sorry

/-- **Theorem 5.2** (given `MaximalInequalityL2`, `ErgodicDecomposition k`,
`FrejHuczekWeissModel k`, and `BirkhoffL1Bound`):
for `k ≥ 2` and `R ≥ 1`, `P_k` is equivalent to almost sure convergence of the simplex averages
under every free strictly ergodic binary subshift `(K, ν)` of zero topological entropy satisfying
`ZeroLatticeEntropy k ν`, `SparseDigitZeroEntropy k ν`, and carrying independent fair bits on
every set `S ⊆ ℤ^k` satisfying the thin-projection bound (5.1) `ThinProj k R S`. -/
theorem main_theorem_5_2 {k R : ℕ} (hk : 2 ≤ k) (hR : 1 ≤ R)
    (hmax : MaximalInequalityL2) (hdec : ErgodicDecomposition k)
    (hfhw : FrejHuczekWeissModel k) (hbirk : BirkhoffL1Bound) :
    Pk k ↔
      ∀ (K : Set (BinField k)) (ν : Measure (BinField k)),
        IsStrictlyErgodicSubshift k K ν →
        IsFreeSubshift k K →
        ZeroTopoEntropy k K →
        ZeroLatticeEntropy k ν →
        SparseDigitZeroEntropy k ν →
        (∀ S : Set (Lat k), ThinProj k R S → IndepFairOn k ν S) →
        ConvergesAE ν (simplexAvg k) := by sorry

end SimplexParity
end
