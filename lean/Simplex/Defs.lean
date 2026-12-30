-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.AEEqFun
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
open Filter Set Topology MeasureTheory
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

theorem add_self (a : Bit) : a + a = 0 := by
  apply Bit.ext
  change a.val + a.val = 0
  fin_cases a <;> decide

theorem neg_eq_self (a : Bit) : -a = a := by
  apply Bit.ext
  change -a.val = a.val
  fin_cases a <;> decide

theorem eq_zero_or_one (a : Bit) : a = 0 ∨ a = 1 := by
  rcases a with ⟨v⟩
  fin_cases v
  · left; rfl
  · right; rfl

end Bit

/-- Lattice vectors in `ℤ^k`. -/
abbrev Lat (k : ℕ) := Fin k → ℤ

/-- Standard basis vector `e_j ∈ ℤ^k`. -/
def basisVec {k : ℕ} (j : Fin k) : Lat k :=
  fun i => if i = j then 1 else 0

/-- Vertex vector `e_0 = 0`, `e_{j+1} = basisVec j` for `j : Fin k`. -/
def vertexVec {k : ℕ} : Fin (k + 1) → Lat k :=
  Fin.cases (0 : Lat k) basisVec

/-- Binary array space `𝔽₂^{ℤ^k}` modeled as `(Fin k → ℤ) → Bit`.
Product of discrete `Bit` gives a compact, zero-dimensional, topological abelian group
with Borel product σ-algebra. -/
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

/-- Universal assertion `P_k`: almost sure convergence of linear commuting multiple
ergodic averages for all commuting probability systems and bounded measurable observations. -/
def Pk (k : ℕ) : Prop :=
  ∀ (sys : CommSystem k) (f : Fin k → sys.X → ℝ),
    (∀ j : Fin k, BoundedMeasurable (f j)) →
    ConvergesAE sys.μ (multiAvg sys.S f)

/-- A stationary law on `BinField k`: a Borel probability measure invariant under all lattice shifts. -/
def IsStationary (k : ℕ) (ν : Measure (BinField k)) : Prop :=
  IsProbabilityMeasure ν ∧ ∀ g : Lat k, MeasurePreserving (shift g) ν ν

/-- An ergodic stationary law on `BinField k`: stationary and every strictly shift-invariant
measurable event has measure `0` or `1`. -/
def IsErgodicShift (k : ℕ) (ν : Measure (BinField k)) : Prop :=
  IsStationary k ν ∧
    ∀ E : Set (BinField k), MeasurableSet E →
      (∀ g : Lat k, shift g ⁻¹' E = E) → ν E = 0 ∨ ν E = 1

/-- The `ℤ^k`-action generated by commuting automorphisms `S : Fin k → X ≃ᵐ X`. -/
def actZ {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (g : Lat k) (x : X) : X :=
  (List.finRange k).foldl (fun y j => (S j : Equiv.Perm X) ^ (g j) <| y) x

/-- Orbit array `i ↦ c(S^i x)` of a binary observation `c : X → Bit`. -/
def orbitArray {X : Type*} [MeasurableSpace X] {k : ℕ}
    (S : Fin k → X ≃ᵐ X) (c : X → Bit) (x : X) : BinField k :=
  fun i => c (actZ S i x)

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

/-- A strictly ergodic subshift `(K, ν)`: minimal subshift with unique invariant probability `ν`. -/
def IsStrictlyErgodicSubshift (k : ℕ) (K : Set (BinField k)) (ν : Measure (BinField k)) : Prop :=
  IsSubshift k K ∧ IsMinimalSubshift k K ∧ IsStationary k ν ∧ ν Kᶜ = 0 ∧
    ∀ ν' : Measure (BinField k), IsStationary k ν' → ν' Kᶜ = 0 → ν' = ν

/-- Number of cube patterns of side `L` appearing in a subshift `K ⊆ BinField k`. -/
def cubePatternCount (k L : ℕ) (K : Set (BinField k)) : ℕ :=
  (Set.image (restrictField (latticeCube k L)) K).ncard

/-- Zero topological entropy of a binary subshift `K ⊆ BinField k`:
`L^{-k} log N_L → 0`. -/
def ZeroTopoEntropy (k : ℕ) (K : Set (BinField k)) : Prop :=
  Tendsto (fun L : ℕ => ((L : ℝ) ^ k)⁻¹ * Real.log (cubePatternCount k L K : ℝ))
    atTop (𝓝 0)

/-- Coordinate projection `π_i : ℤ^k → ℤ^{k-1}` deleting coordinate `i`,
modeled as zeroing coordinate `i`. -/
def dropCoord {k : ℕ} (i : Fin k) (g : Lat k) : Lat k :=
  fun j => if j = i then 0 else g j

/-- Thin-projection condition (5.1) of Section 5.1:
`|F| ≤ R ∑_{i=1}^k |π_i F|` for every finite `F ⊆ S`. -/
def ThinProj (k R : ℕ) (S : Set (Lat k)) : Prop :=
  ∀ F : Finset (Lat k), (↑F : Set (Lat k)) ⊆ S →
    F.card ≤ R * ∑ i : Fin k, (F.image (dropCoord i)).card

/-- Independent fair bits on every finite subset of `S ⊆ ℤ^k`. -/
def IndepFairOn (k : ℕ) (ν : Measure (BinField k)) (S : Set (Lat k)) : Prop :=
  ∀ F : Finset (Lat k), (↑F : Set (Lat k)) ⊆ S →
    ∀ pat : F → Bit, ν {w : BinField k | restrictField F w = pat} = (2 : ENNReal)⁻¹ ^ F.card

/-- Standard `ℤ^k` ergodic decomposition on `BinField k` (Varadarajan / Farrell / Einsiedler–Ward):
if a Borel measurable event holds almost everywhere for every ergodic stationary law, then it
holds almost everywhere for every stationary law. -/
def ErgodicDecomposition (k : ℕ) : Prop :=
  ∀ E : Set (BinField k), MeasurableSet E →
    (∀ ν : Measure (BinField k), IsErgodicShift k ν → ν Eᶜ = 0) →
    (∀ ν : Measure (BinField k), IsStationary k ν → ν Eᶜ = 0)

/-- Floor projection `m(s) = ⌊A s⌋` coordinatewise for a real `d × k` matrix `A` (Section 4.1). -/
def floorProj {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ) (s : Lat k) : Lat d :=
  fun r => ⌊∑ j : Fin k, A r j * (s j : ℝ)⌋

/-- Vertex separation hypothesis of Theorem 4.2: `0, A e_1, ..., A e_k` are pairwise distinct. -/
def SeparatesVertices {d k : ℕ} (A : Matrix (Fin d) (Fin k) ℝ) : Prop :=
  Function.Injective (fun v : Fin (k + 1) =>
    fun r : Fin d => ∑ j : Fin k, A r j * (vertexVec v j : ℝ))

end SimplexParity
end
