-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Simplex.Theorem31
public import Simplex.Theorem32
public import Simplex.Theorem41
public import Simplex.Theorem42
public import Simplex.Theorem51
public import Simplex.Theorem52

@[expose] public section
noncomputable section
open Filter Set Topology MeasureTheory
namespace SimplexParity

/-- **Theorem 3.1** (stationary equivalence, proved from Lean's three standard axioms alone):
for every `k ≥ 1`, the linear commuting pointwise ergodic assertion `P_k` is equivalent to
almost sure convergence of `(1 / N) ∑_{n=1}^N (-1)^{L_n(w)}` under every stationary law on
`BinField k`. -/
theorem main_theorem_3_1_stationary {k : ℕ} (hk : 1 ≤ k) :
    Pk k ↔ ∀ ν : Measure (BinField k), IsStationary k ν → ConvergesAE ν (simplexAvg k) :=
  theorem_3_1_stationary hk

/-- **Theorem 3.1** (full statement, given `ℤ^k` ergodic decomposition on `BinField k`):
for every `k ≥ 1`, `P_k` is equivalent to almost sure convergence of the binary simplex
parity averages under every stationary law, and equivalently under every ergodic stationary law. -/
theorem main_theorem_3_1 {k : ℕ} (hk : 1 ≤ k) (hdec : ErgodicDecomposition k) :
    (Pk k ↔ ∀ ν : Measure (BinField k), IsStationary k ν → ConvergesAE ν (simplexAvg k)) ∧
    (Pk k ↔ ∀ ν : Measure (BinField k), IsErgodicShift k ν → ConvergesAE ν (simplexAvg k)) :=
  theorem_3_1 hk hdec

/-- **Theorem 3.2** (given `MaximalInequalityL2` and `ErgodicDecomposition k`):
for every `k ≥ 1`, `P_k` is equivalent to almost sure convergence of the simplex averages
under every ergodic stationary binary field of zero full-lattice Shannon entropy per site. -/
theorem main_theorem_3_2 {k : ℕ} (hk : 1 ≤ k)
    (hmax : MaximalInequalityL2) (hdec : ErgodicDecomposition k) :
    Pk k ↔
      ∀ ν : Measure (BinField k),
        IsErgodicShift k ν →
        ZeroLatticeEntropy k ν →
        ConvergesAE ν (simplexAvg k) :=
  theorem_3_2 hk hmax hdec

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
        ConvergesAE ν (simplexAvg k) :=
  theorem_4_1 hk hm hmax hdec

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
      atTop (𝓝 0) :=
  @theorem_4_2_forward d k hd hk X m₀ μ _ S hSmp hScomm T hTmp hTcomm m hm hmT A hsep M α hα h41 h42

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
        ((L : ℝ) ^ d)⁻¹ * condEntropySubalg μ ⊥ (joinObs T (latticeCube d L) α) = Real.log 2 :=
  theorem_4_2_sharpness hd hk A hnotsep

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
        ConvergesAE ν (simplexAvg k) :=
  theorem_5_1 hk hm hmax hdec hfhw hbirk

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
        ConvergesAE ν (simplexAvg k) :=
  theorem_5_2 hk hR hmax hdec hfhw hbirk

end SimplexParity
end
